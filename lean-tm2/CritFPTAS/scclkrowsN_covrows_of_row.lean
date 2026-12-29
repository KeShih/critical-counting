import CritFPTAS.SCClkRowsDefsStmt
import CritFPTAS.SCForestCharge

/-!
# scclkrows node `covrows_of_row` ([COVROWS-ASM], glue): proof

Frozen statement: `SCClkRowsNodes.lean` v1, line 598 (`N.covrows_of_row`, sha256 of the frozen
file `9cf16fa6…612466`). `covrows_of_row_proof` has, verbatim, the frozen type (no `may_assume`
hypothesis is used); `covrows_of_row` has the plan signature of `frozen/scclkrows/plan/PlanSigs.lean`
(the frozen binders plus `(H_charge_union : ChargeUnionStmt d)`, unused) for the assembler.

Source (observing.tex, proof of Theorem `covrows`): "For `v ∈ B_i`, `x ∈ B_j` with `j ≠ i`, the
last Green entry is at most `C Gr^H_{≤10r+2}(i,j)` by adjoining a step at each end if necessary and
splicing. Thus the sum over these pairs is `O(Z)`, using (rootcontact) with `w = 0` … The bound
`C(𝖳V')(v)` summed over sources `v ∈ B_i` and `i ∈ X` gives a path cost by (clockmajor), Lemma
`blockrows` and neighbor comparison, since each source is within distance two of a pivot. Add this
cost to `Z`."

## Proof

Fix a bare-live prefix with path `l`, roots `X`, exterior `H`, and a model assignment `mdl`. For a
root `i` and a source `x ∈ B_i` put `U = ⋃_{j ∈ X∖{i}} (B_j ∖ {x}) ⊆ 𝓑_1 ∖ {x}`.

1. Each `y` lies in at most `d+2` of the `B_j` (`covrows_of_row_card_srcRoots`), so the inner sum of
   `rowsQ` at `(i,x)` is at most `(d+2) Σ_{y∈U} N(x,y)²` (`covrows_of_row_dcount_le`).
2. ROW (`hrow`) at `v = x`, `U`: `Σ_{y∈U} N(x,y)² ≤ C W(x) + C Σ_k 2^{-8k} Σ_{y∈U} G^H_{≤10·2^k}(x,y)`.
3. `Σ_{y∈U} G^H_{≤m}(x,y) ≤ Σ_{j∈X∖{i}} Σ_{y∈B_j} G^H_{≤m}(x,y)` (union bound) and, adjoining a step
   at each end (`SCGreen.nbr_bound` in `H`, maximum degree `≤ d+1`, twice, with `greenLe_symm`,
   `greenLe_mono` for the trivial step), `G^H_{≤m}(x,y) ≤ K² G^H_{≤m+2}(i,j)`; `|B_j| ≤ d+2`.
4. Summing over `x ∈ B_i` (`|B_i| ≤ d+2`) and `i ∈ X`:
   `rowsQ ≤ (d+2)C Σ_{i∈X} Σ_{x∈B_i} W(x) + (d+2)³ C K² Σ_k 2^{-8k} Σ_{i∈X} Σ_{j∈X∖{i}} G^H_{≤10·2^k+2}(i,j)`.
5. **Contact part.** `Σ_{i∈X} Σ_{j∈X∖{i}} G^H_{≤h}(i,j) ≤ rootContact(0,h)` (`G_{≤0}(i,i) ≥ 1`), which
   (C4) (`hc4`) bounds by `C₂ (h+2)² Z_c`; with `h = 10·2^k+2`,
   `Σ_k 2^{-8k} (10·2^k+4)² ≤ 392` (`covrows_of_row_geom`).
6. **Large-row part.** Every root is a `G[S]`-neighbour of a pivot `v ∈ l` and `B_i` lies in the
   `G[S]`-ball of radius `2` about that pivot, so `Σ_{i∈X} Σ_{x∈B_i} W(x) ≤ (d+1) Σ_{v∈l} Σ_{dist(v,y)≤2}
   W(y)` (`covrows_of_row_W_piv`) `= (d+1) Σ_{j≤t} a(P_j)` with `a = curVal P (ballSum G[S] W 2)` the
   predictable sequence `f(v_j)` (`covrows_of_row_piv_sum`). By `hball` at `r = 2` (`‖W‖_G ≤ C_W` from
   ROW) `a` has cost norm `≤ M_W = C_b·max(C_W,0)+1`, so `Z_W = 1 + cumSum a` is a charge
   (`SCForest.isCharge_of_unifRem`) and `Σ_{j≤t} a(P_j) ≤ M_W Z_W` (the row `j = N`, absent from
   `cumSum`, by the `k = 1` case of `UnifRem`; `covrows_of_row_prefix_bound`).
7. `Z = Z_c + Z_W` is a charge (`SCForest.isCharge_add`), and `rowsQ ≤ C₂ Z` with
   `C₂ = (d+2)C(d+1)M_W + (d+2)³ C K² · 392 C₂(C4)`.

Constants (P16): `c = min(c_{C4}, 1/(2M_W))/2`, `C₁ = max(C₁(C4), 1 + 1/(2M_W log 2))` and `C₂` above
depend only on `d` and the constants of `hrow`, `hc4`, `hball`, `nbr_bound`; they are chosen before
the problem, `n`, `N`.

## Reused

`SCForest.isCharge_of_unifRem`, `SCForest.isCharge_add`, `SCForest.IsCharge`, `SCForest.exX`/`exH`/
`extRoots`/`extG` (SCForestCharge/SCForestDefs); `SCGreen.nbr_bound`, `SCGreen.greenLe_nonneg`,
`SCGreen.greenLe_mono`, `SCGreen.greenLe_symm` (SCGreenSplice/SCGreenDefs, root);
`SCGreen.barePath_wpre_self`, `SCGreen.barePath_wpre_tail`, `SCGreen.barePath_wpre_tail_live`
(sngreenN_barePath_wpre, root); `DirectedProblem.GS_degree_le` (ScaleLocal); `remSum`, `cumSum`,
`UnifRem` (ScaleDefs). Adapted (copied with a new name, since neither file is importable): the
consumer-check lemmas `Check.card_srcRoots_le`, `Check.one_le_greenLe_zero`, `Check.roots_green_le`
(`frozen/scclkrows/ConsumerCheck.scratch.lean`), and the letter-model plumbing of the parallel node
file `scclkrowsN_rootcost_fixed.lean` (`rootcost_fixed_wpre_wpre`, `_live_wpre`, `_cumSum_eq`, `_pt`,
`_norm_nonneg`, `_sum_le`, `_preVal_wpre`, `_prefix_bound`; themselves adapted from SC-FOREST node
lemmas). Mathlib: `SimpleGraph.degree_le_of_le`, `SimpleGraph.card_neighborFinset_eq_degree`,
`Finset.sum_comm`, `Finset.sum_ite`, `Finset.card_pos`, `sum_geometric_two_le`, `pow_le_of_le_one`.
Negative search: no union bound / bounded-multiplicity double counting `Σ_{j∈s} Σ_{y∈B_j} f ≤
K Σ_{y∈⋃B_j} f` for real sums in Mathlib (`Finset.card_biUnion_le` is the cardinality case only) or
`CritFPTAS`, so the two-line `covrows_of_row_dcount` (and its two corollaries) is written here.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCClkRows
namespace NP

open Finset SimpleGraph

/-! ## §1. Double counting over a union -/

section dcount

variable {ι β : Type*} [DecidableEq ι] [DecidableEq β]

/-- `Σ_{j∈s} Σ_{y∈B_j} f(y) = Σ_{y ∈ ⋃ B_j} #{j ∈ s : y ∈ B_j} f(y)`. -/
theorem covrows_of_row_dcount (s : Finset ι) (B : ι → Finset β) (f : β → ℝ) :
    ∑ j ∈ s, ∑ y ∈ B j, f y =
      ∑ y ∈ s.biUnion B, ((s.filter (fun j => y ∈ B j)).card : ℝ) * f y := by
  have h1 : ∀ j ∈ s, ∑ y ∈ B j, f y = ∑ y ∈ s.biUnion B, if y ∈ B j then f y else 0 := by
    intro j hj
    rw [← Finset.sum_filter]
    congr 1
    ext y
    simp only [mem_filter, mem_biUnion]
    exact ⟨fun hy => ⟨⟨j, hj, hy⟩, hy⟩, fun h => h.2⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]

/-- Double counting with bounded multiplicity: `Σ_{j∈s} Σ_{y∈B_j} f(y) ≤ K Σ_{y∈⋃B_j} f(y)`. -/
theorem covrows_of_row_dcount_le (s : Finset ι) (B : ι → Finset β) (f : β → ℝ)
    (hf : ∀ y, 0 ≤ f y) (K : ℕ) (hK : ∀ y, (s.filter (fun j => y ∈ B j)).card ≤ K) :
    ∑ j ∈ s, ∑ y ∈ B j, f y ≤ (K : ℝ) * ∑ y ∈ s.biUnion B, f y := by
  rw [covrows_of_row_dcount, Finset.mul_sum]
  exact Finset.sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hK y) (hf y)

/-- The union bound: `Σ_{y∈⋃B_j} f(y) ≤ Σ_{j∈s} Σ_{y∈B_j} f(y)` for `f ≥ 0`. -/
theorem covrows_of_row_union_le (s : Finset ι) (B : ι → Finset β) (f : β → ℝ)
    (hf : ∀ y, 0 ≤ f y) :
    ∑ y ∈ s.biUnion B, f y ≤ ∑ j ∈ s, ∑ y ∈ B j, f y := by
  rw [covrows_of_row_dcount]
  refine Finset.sum_le_sum fun y hy => ?_
  obtain ⟨j, hj, hyj⟩ := mem_biUnion.1 hy
  have h1 : (1 : ℝ) ≤ ((s.filter (fun j => y ∈ B j)).card : ℝ) := by
    exact_mod_cast Finset.card_pos.2 ⟨j, mem_filter.2 ⟨hj, hyj⟩⟩
  nlinarith [hf y]

end dcount

/-! ## §2. The dyadic constant -/

/-- `Σ_k 2^{-8k} (0 + (10·2^k+2) + 2)² ≤ 392` (the (C4) factor `(w+h+2)²` at `w = 0`,
`h = 10·2^k + 2`). -/
theorem covrows_of_row_geom (n : ℕ) :
    ∑ k ∈ range n, (((2 : ℝ) ^ k)⁻¹) ^ 8 *
      (((0 : ℕ) : ℝ) + ((10 * 2 ^ k + 2 : ℕ) : ℝ) + 2) ^ 2 ≤ 392 := by
  have hterm : ∀ k : ℕ, (((2 : ℝ) ^ k)⁻¹) ^ 8 *
      (((0 : ℕ) : ℝ) + ((10 * 2 ^ k + 2 : ℕ) : ℝ) + 2) ^ 2 ≤ 196 * (1 / (2 : ℝ)) ^ k := by
    intro k
    set a : ℝ := (2 : ℝ) ^ k with ha
    have ha1 : 1 ≤ a := one_le_pow₀ (by norm_num)
    have ha0 : 0 < a := by linarith
    set b : ℝ := a⁻¹ with hb
    have hb0 : 0 ≤ b := inv_nonneg.2 ha0.le
    have hb1 : b ≤ 1 := inv_le_one_of_one_le₀ ha1
    have hba : b * a = 1 := inv_mul_cancel₀ (ne_of_gt ha0)
    have hcast : ((0 : ℕ) : ℝ) + ((10 * 2 ^ k + 2 : ℕ) : ℝ) + 2 = 10 * a + 4 := by
      rw [ha]; push_cast; ring
    have hhalf : (1 / (2 : ℝ)) ^ k = b := by rw [hb, ha, one_div, inv_pow]
    rw [hcast, hhalf]
    have h1 : (10 * a + 4) ^ 2 ≤ 196 * a ^ 2 := by nlinarith
    have h6 : b ^ 6 ≤ b := pow_le_of_le_one hb0 hb1 (by norm_num)
    calc b ^ 8 * (10 * a + 4) ^ 2 ≤ b ^ 8 * (196 * a ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (pow_nonneg hb0 _)
      _ = 196 * b ^ 6 * (b * a) ^ 2 := by ring
      _ = 196 * b ^ 6 := by rw [hba]; ring
      _ ≤ 196 * b := by linarith
  calc ∑ k ∈ range n, (((2 : ℝ) ^ k)⁻¹) ^ 8 *
        (((0 : ℕ) : ℝ) + ((10 * 2 ^ k + 2 : ℕ) : ℝ) + 2) ^ 2
      ≤ ∑ k ∈ range n, 196 * (1 / (2 : ℝ)) ^ k := sum_le_sum fun k _ => hterm k
    _ = 196 * ∑ k ∈ range n, (1 / (2 : ℝ)) ^ k := by rw [mul_sum]
    _ ≤ 196 * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le n) (by norm_num)
    _ = 392 := by norm_num

/-! ## §3. The exterior: degrees, closed neighbourhoods, roots -/

section ext

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

theorem covrows_of_row_exH_le (l : List V) : SCForest.exH P l ≤ P.GS := fun _ _ h => h.1

/-- The exterior has maximum degree `≤ d + 1`. -/
theorem covrows_of_row_exH_degree (l : List V) (v : V) : (SCForest.exH P l).degree v ≤ d + 1 :=
  (degree_le_of_le (covrows_of_row_exH_le P l)).trans (P.GS_degree_le v)

/-- `|B_i| ≤ d + 2`. -/
theorem covrows_of_row_card_nbH (l : List V) (i : V) : (nbH P l i).card ≤ d + 2 := by
  unfold nbH
  calc (insert i ((SCForest.exH P l).neighborFinset i)).card
      ≤ ((SCForest.exH P l).neighborFinset i).card + 1 := card_insert_le _ _
    _ = (SCForest.exH P l).degree i + 1 := by rw [card_neighborFinset_eq_degree]
    _ ≤ d + 2 := by have := covrows_of_row_exH_degree P l i; omega

/-- Each source `x` lies in at most `d+2` of the `B_i` (adapted from the consumer check
`Check.card_srcRoots_le`). -/
theorem covrows_of_row_card_srcRoots (l : List V) (x : V) :
    ((SCForest.exX P l).filter (fun i => x ∈ nbH P l i)).card ≤ d + 2 := by
  have hsub : (SCForest.exX P l).filter (fun i => x ∈ nbH P l i) ⊆
      insert x (P.GS.neighborFinset x) := by
    intro i hi
    rw [mem_filter] at hi
    have h2 := hi.2
    simp only [nbH, mem_insert, SimpleGraph.mem_neighborFinset] at h2
    rcases h2 with h | h
    · exact mem_insert.2 (Or.inl h.symm)
    · exact mem_insert_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).2 h.1.symm)
  calc _ ≤ (insert x (P.GS.neighborFinset x)).card := card_le_card hsub
    _ ≤ (P.GS.neighborFinset x).card + 1 := card_insert_le _ _
    _ = P.GS.degree x + 1 := by rw [SimpleGraph.card_neighborFinset_eq_degree]
    _ ≤ d + 2 := by have := P.GS_degree_le x; omega

/-- `B_i ⊆ 𝓑_1` for a root `i`. -/
theorem covrows_of_row_nbH_ballX (l : List V) {i : V} (hi : i ∈ SCForest.exX P l) {x : V}
    (hx : x ∈ nbH P l i) : x ∈ ballX P l 1 := by
  simp only [ballX, mem_filter, mem_univ, true_and]
  simp only [nbH, mem_insert, mem_neighborFinset] at hx
  rcases hx with rfl | hx
  · exact ⟨x, hi, Walk.nil, by simp⟩
  · exact ⟨i, hi, Walk.cons hx.symm Walk.nil, by simp⟩

/-- `G_{≤0}(i,i) ≥ 1` (the trivial path; adapted from `Check.one_le_greenLe_zero`). -/
theorem covrows_of_row_one_le_greenLe_zero (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    1 ≤ SCGreen.greenLe G d 0 i i := by
  unfold SCGreen.greenLe
  have hnil : (⟨Walk.nil, Walk.IsPath.nil⟩ : G.Path i i) ∈
      (univ : Finset (G.Path i i)).filter (fun p => p.1.length ≤ 0) := by simp
  refine le_trans ?_ (single_le_sum (f := fun p : G.Path i i => ((d : ℝ)⁻¹) ^ p.1.length)
    (fun _ _ => pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _) hnil)
  simp

/-- `Σ_{i∈X} Σ_{y∈X∖{i}} G^H_{≤h}(i,y) ≤ rootContact(0, h)` (adapted from `Check.roots_green_le`). -/
theorem covrows_of_row_roots_green_le (l : List V) (h : ℕ) :
    ∑ i ∈ SCForest.exX P l, ∑ y ∈ (SCForest.exX P l).erase i,
        SCGreen.greenLe (SCForest.exH P l) d h i y ≤ rootContact P l 0 h := by
  unfold rootContact
  refine sum_le_sum fun i _ => ?_
  have hS0 : 0 ≤ ∑ y ∈ (SCForest.exX P l).erase i, SCGreen.greenLe (SCForest.exH P l) d h i y :=
    sum_nonneg fun _ _ => SCGreen.greenLe_nonneg _ _ _ _ _
  calc ∑ y ∈ (SCForest.exX P l).erase i, SCGreen.greenLe (SCForest.exH P l) d h i y
      ≤ SCGreen.greenLe (SCForest.exH P l) d 0 i i *
          ∑ y ∈ (SCForest.exX P l).erase i, SCGreen.greenLe (SCForest.exH P l) d h i y :=
        le_mul_of_one_le_left hS0 (covrows_of_row_one_le_greenLe_zero _ i)
    _ ≤ ∑ x, SCGreen.greenLe (SCForest.exH P l) d 0 i x *
          ∑ y ∈ (SCForest.exX P l).erase i, SCGreen.greenLe (SCForest.exH P l) d h x y :=
        single_le_sum (f := fun x => SCGreen.greenLe (SCForest.exH P l) d 0 i x *
          ∑ y ∈ (SCForest.exX P l).erase i, SCGreen.greenLe (SCForest.exH P l) d h x y)
          (fun x _ => mul_nonneg (SCGreen.greenLe_nonneg _ _ _ _ _)
            (sum_nonneg fun _ _ => SCGreen.greenLe_nonneg _ _ _ _ _)) (mem_univ i)

/-! ## §4. Neighbour comparison at both ends -/

variable {l : List V} {K : ℝ}

/-- One end: `G^H_{≤m}(z,y) ≤ K G^H_{≤m+1}(i,y)` for `z ∈ B_i`. -/
theorem covrows_of_row_nbr_step (hK1 : 1 ≤ K)
    (hK : ∀ (x x' : V), (SCForest.exH P l).Adj x x' → ∀ (h : ℕ) (y : V),
      SCGreen.greenLe (SCForest.exH P l) d h x y ≤
        K * SCGreen.greenLe (SCForest.exH P l) d (h + 1) x' y)
    {i z : V} (hz : z ∈ nbH P l i) (m : ℕ) (y : V) :
    SCGreen.greenLe (SCForest.exH P l) d m z y ≤
      K * SCGreen.greenLe (SCForest.exH P l) d (m + 1) i y := by
  simp only [nbH, mem_insert, mem_neighborFinset] at hz
  rcases hz with rfl | hz
  · have h1 := SCGreen.greenLe_mono (SCForest.exH P l) d (Nat.le_succ m) z y
    have h0 := SCGreen.greenLe_nonneg (SCForest.exH P l) d (m + 1) z y
    nlinarith
  · exact hK z i hz.symm m y

/-- Both ends ("adjoining a step at each end if necessary"):
`G^H_{≤m}(x,y) ≤ K² G^H_{≤m+2}(i,j)` for `x ∈ B_i`, `y ∈ B_j`. -/
theorem covrows_of_row_nbr_two (hK1 : 1 ≤ K)
    (hK : ∀ (x x' : V), (SCForest.exH P l).Adj x x' → ∀ (h : ℕ) (y : V),
      SCGreen.greenLe (SCForest.exH P l) d h x y ≤
        K * SCGreen.greenLe (SCForest.exH P l) d (h + 1) x' y)
    {i j x y : V} (hx : x ∈ nbH P l i) (hy : y ∈ nbH P l j) (m : ℕ) :
    SCGreen.greenLe (SCForest.exH P l) d m x y ≤
      K ^ 2 * SCGreen.greenLe (SCForest.exH P l) d (m + 2) i j := by
  have h1 := covrows_of_row_nbr_step P hK1 hK hx m y
  have h2 := covrows_of_row_nbr_step P hK1 hK hy (m + 1) i
  rw [SCGreen.greenLe_symm (SCForest.exH P l) d (m + 1) i y]
    at h1
  rw [SCGreen.greenLe_symm (SCForest.exH P l) d (m + 1 + 1) j i] at h2
  have hK0 : 0 ≤ K := by linarith
  calc SCGreen.greenLe (SCForest.exH P l) d m x y
      ≤ K * SCGreen.greenLe (SCForest.exH P l) d (m + 1) y i := h1
    _ ≤ K * (K * SCGreen.greenLe (SCForest.exH P l) d (m + 1 + 1) i j) :=
        mul_le_mul_of_nonneg_left h2 hK0
    _ = K ^ 2 * SCGreen.greenLe (SCForest.exH P l) d (m + 2) i j := by ring

/-! ## §5. The deterministic bound at a prefix -/

/-- **The inner sum at one root `i` and source `x ∈ B_i`** (steps 1–3). -/
theorem covrows_of_row_ix (mdl : V → Finset V × (V → ℝ)) {C : ℝ} (hC : 0 ≤ C) (hK1 : 1 ≤ K)
    (hK : ∀ (x x' : V), (SCForest.exH P l).Adj x x' → ∀ (h : ℕ) (y : V),
      SCGreen.greenLe (SCForest.exH P l) d h x y ≤
        K * SCGreen.greenLe (SCForest.exH P l) d (h + 1) x' y)
    (W : V → ℝ)
    (hrow : ∀ x ∈ ballX P l 1, ∀ U ⊆ (ballX P l 1).erase x,
      ∑ y ∈ U, ncov P.GS (mdl x).2 (mdl x).1 x y ^ 2 ≤
        C * W x + C * ∑ k ∈ range (Fintype.card V + 1), (((2 : ℝ) ^ k)⁻¹) ^ 8 *
          ∑ y ∈ U, SCGreen.greenLe (SCForest.exH P l) d (10 * 2 ^ k) x y)
    {i : V} (hi : i ∈ SCForest.exX P l) {x : V} (hx : x ∈ nbH P l i) :
    ∑ j ∈ (SCForest.exX P l).erase i, ∑ y ∈ (nbH P l j).erase x,
        ncov P.GS (mdl x).2 (mdl x).1 x y ^ 2 ≤
      ((d : ℝ) + 2) * (C * W x + C * ∑ k ∈ range (Fintype.card V + 1), (((2 : ℝ) ^ k)⁻¹) ^ 8 *
        (((d : ℝ) + 2) * K ^ 2 * ∑ j ∈ (SCForest.exX P l).erase i,
          SCGreen.greenLe (SCForest.exH P l) d (10 * 2 ^ k + 2) i j)) := by
  set s := (SCForest.exX P l).erase i with hs
  set B' : V → Finset V := fun j => (nbH P l j).erase x with hB'
  set U := s.biUnion B' with hU
  have hUsub : U ⊆ (ballX P l 1).erase x := by
    intro y hy
    obtain ⟨j, hj, hyj⟩ := mem_biUnion.1 hy
    have hyj' := mem_erase.1 hyj
    exact mem_erase.2 ⟨hyj'.1, covrows_of_row_nbH_ballX P l (mem_of_mem_erase hj) hyj'.2⟩
  -- step 1: multiplicity `≤ d + 2`
  have h1 : ∑ j ∈ s, ∑ y ∈ B' j, ncov P.GS (mdl x).2 (mdl x).1 x y ^ 2 ≤
      ((d + 2 : ℕ) : ℝ) * ∑ y ∈ U, ncov P.GS (mdl x).2 (mdl x).1 x y ^ 2 := by
    refine covrows_of_row_dcount_le s B' _ (fun _ => sq_nonneg _) (d + 2) fun y => ?_
    refine le_trans (card_le_card ?_) (covrows_of_row_card_srcRoots P l y)
    intro j hj
    rw [mem_filter] at hj ⊢
    exact ⟨mem_of_mem_erase hj.1, mem_of_mem_erase hj.2⟩
  -- step 2: ROW
  have h2 := hrow x (covrows_of_row_nbH_ballX P l hi hx) U hUsub
  -- step 3: Green entries to root pairs
  have h3 : ∀ k : ℕ, ∑ y ∈ U, SCGreen.greenLe (SCForest.exH P l) d (10 * 2 ^ k) x y ≤
      ((d : ℝ) + 2) * K ^ 2 * ∑ j ∈ s,
        SCGreen.greenLe (SCForest.exH P l) d (10 * 2 ^ k + 2) i j := by
    intro k
    have hu := covrows_of_row_union_le s B'
      (fun y => SCGreen.greenLe (SCForest.exH P l) d (10 * 2 ^ k) x y)
      (fun y => SCGreen.greenLe_nonneg _ _ _ _ _)
    refine hu.trans ?_
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    have hsub : ∑ y ∈ B' j, SCGreen.greenLe (SCForest.exH P l) d (10 * 2 ^ k) x y ≤
        ∑ y ∈ nbH P l j, SCGreen.greenLe (SCForest.exH P l) d (10 * 2 ^ k) x y :=
      sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
        fun _ _ _ => SCGreen.greenLe_nonneg _ _ _ _ _
    refine hsub.trans ?_
    have hpt : ∀ y ∈ nbH P l j, SCGreen.greenLe (SCForest.exH P l) d (10 * 2 ^ k) x y ≤
        K ^ 2 * SCGreen.greenLe (SCForest.exH P l) d (10 * 2 ^ k + 2) i j :=
      fun y hy => covrows_of_row_nbr_two P hK1 hK hx hy (10 * 2 ^ k)
    refine (sum_le_sum hpt).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have hc : ((nbH P l j).card : ℝ) ≤ (d : ℝ) + 2 := by
      exact_mod_cast covrows_of_row_card_nbH P l j
    have hg : 0 ≤ K ^ 2 * SCGreen.greenLe (SCForest.exH P l) d (10 * 2 ^ k + 2) i j :=
      mul_nonneg (sq_nonneg _) (SCGreen.greenLe_nonneg _ _ _ _ _)
    calc ((nbH P l j).card : ℝ) * (K ^ 2 *
          SCGreen.greenLe (SCForest.exH P l) d (10 * 2 ^ k + 2) i j)
        ≤ ((d : ℝ) + 2) * (K ^ 2 *
          SCGreen.greenLe (SCForest.exH P l) d (10 * 2 ^ k + 2) i j) :=
          mul_le_mul_of_nonneg_right hc hg
      _ = ((d : ℝ) + 2) * K ^ 2 *
          SCGreen.greenLe (SCForest.exH P l) d (10 * 2 ^ k + 2) i j := by ring
  have h3' : ∑ k ∈ range (Fintype.card V + 1), (((2 : ℝ) ^ k)⁻¹) ^ 8 *
        ∑ y ∈ U, SCGreen.greenLe (SCForest.exH P l) d (10 * 2 ^ k) x y ≤
      ∑ k ∈ range (Fintype.card V + 1), (((2 : ℝ) ^ k)⁻¹) ^ 8 *
        (((d : ℝ) + 2) * K ^ 2 * ∑ j ∈ s,
          SCGreen.greenLe (SCForest.exH P l) d (10 * 2 ^ k + 2) i j) :=
    sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h3 k) (by positivity)
  have hcast : ((d + 2 : ℕ) : ℝ) = (d : ℝ) + 2 := by push_cast; ring
  rw [hcast] at h1
  have hd0 : (0 : ℝ) ≤ (d : ℝ) + 2 := by positivity
  calc ∑ j ∈ s, ∑ y ∈ (nbH P l j).erase x, ncov P.GS (mdl x).2 (mdl x).1 x y ^ 2
      = ∑ j ∈ s, ∑ y ∈ B' j, ncov P.GS (mdl x).2 (mdl x).1 x y ^ 2 := rfl
    _ ≤ ((d : ℝ) + 2) * ∑ y ∈ U, ncov P.GS (mdl x).2 (mdl x).1 x y ^ 2 := h1
    _ ≤ ((d : ℝ) + 2) * (C * W x + C * ∑ k ∈ range (Fintype.card V + 1),
          (((2 : ℝ) ^ k)⁻¹) ^ 8 * (((d : ℝ) + 2) * K ^ 2 * ∑ j ∈ s,
            SCGreen.greenLe (SCForest.exH P l) d (10 * 2 ^ k + 2) i j)) := by
        refine mul_le_mul_of_nonneg_left (h2.trans ?_) hd0
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h3' hC)

/-- **The deterministic bound at a prefix** (step 4). -/
theorem covrows_of_row_prefix (mdl : V → Finset V × (V → ℝ)) {C : ℝ} (hC : 0 ≤ C) (hK1 : 1 ≤ K)
    (hK : ∀ (x x' : V), (SCForest.exH P l).Adj x x' → ∀ (h : ℕ) (y : V),
      SCGreen.greenLe (SCForest.exH P l) d h x y ≤
        K * SCGreen.greenLe (SCForest.exH P l) d (h + 1) x' y)
    (W : V → ℝ)
    (hrow : ∀ x ∈ ballX P l 1, ∀ U ⊆ (ballX P l 1).erase x,
      ∑ y ∈ U, ncov P.GS (mdl x).2 (mdl x).1 x y ^ 2 ≤
        C * W x + C * ∑ k ∈ range (Fintype.card V + 1), (((2 : ℝ) ^ k)⁻¹) ^ 8 *
          ∑ y ∈ U, SCGreen.greenLe (SCForest.exH P l) d (10 * 2 ^ k) x y) :
    rowsQ P l mdl ≤
      ((d : ℝ) + 2) * C * ∑ i ∈ SCForest.exX P l, ∑ x ∈ nbH P l i, W x +
        ((d : ℝ) + 2) ^ 2 * C * ∑ i ∈ SCForest.exX P l,
          ∑ k ∈ range (Fintype.card V + 1), (((2 : ℝ) ^ k)⁻¹) ^ 8 *
            (((d : ℝ) + 2) * K ^ 2 * ∑ j ∈ (SCForest.exX P l).erase i,
              SCGreen.greenLe (SCForest.exH P l) d (10 * 2 ^ k + 2) i j) := by
  unfold rowsQ
  set E : V → ℝ := fun i => ∑ k ∈ range (Fintype.card V + 1), (((2 : ℝ) ^ k)⁻¹) ^ 8 *
    (((d : ℝ) + 2) * K ^ 2 * ∑ j ∈ (SCForest.exX P l).erase i,
      SCGreen.greenLe (SCForest.exH P l) d (10 * 2 ^ k + 2) i j) with hE
  have hE0 : ∀ i, 0 ≤ E i := fun i => sum_nonneg fun k _ => mul_nonneg (by positivity)
    (mul_nonneg (by positivity) (sum_nonneg fun _ _ => SCGreen.greenLe_nonneg _ _ _ _ _))
  have hd0 : (0 : ℝ) ≤ (d : ℝ) + 2 := by positivity
  have hper : ∀ i ∈ SCForest.exX P l,
      ∑ x ∈ nbH P l i, ∑ j ∈ (SCForest.exX P l).erase i, ∑ y ∈ (nbH P l j).erase x,
          ncov P.GS (mdl x).2 (mdl x).1 x y ^ 2 ≤
        ((d : ℝ) + 2) * C * ∑ x ∈ nbH P l i, W x + ((d : ℝ) + 2) ^ 2 * C * E i := by
    intro i hi
    have hb : ∀ x ∈ nbH P l i,
        ∑ j ∈ (SCForest.exX P l).erase i, ∑ y ∈ (nbH P l j).erase x,
          ncov P.GS (mdl x).2 (mdl x).1 x y ^ 2 ≤
        ((d : ℝ) + 2) * C * W x + ((d : ℝ) + 2) * C * E i := by
      intro x hx
      have := covrows_of_row_ix P mdl hC hK1 hK W hrow hi hx
      calc _ ≤ _ := this
        _ = ((d : ℝ) + 2) * C * W x + ((d : ℝ) + 2) * C * E i := by rw [hE]; ring
    refine (sum_le_sum hb).trans ?_
    rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    have hc : ((nbH P l i).card : ℝ) ≤ (d : ℝ) + 2 := by
      exact_mod_cast covrows_of_row_card_nbH P l i
    have hq : 0 ≤ ((d : ℝ) + 2) * C * E i := mul_nonneg (mul_nonneg hd0 hC) (hE0 i)
    have : ((nbH P l i).card : ℝ) * (((d : ℝ) + 2) * C * E i) ≤
        ((d : ℝ) + 2) * (((d : ℝ) + 2) * C * E i) := mul_le_mul_of_nonneg_right hc hq
    nlinarith
  refine (sum_le_sum hper).trans (le_of_eq ?_)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]

/-! ## §6. The large-row part: sources near pivots -/

/-- **Sources within distance two of a pivot** (step 6): `Σ_{i∈X} Σ_{x∈B_i} W(x) ≤
(d+1) Σ_{v∈l} Σ_{dist_{G[S]}(v,y) ≤ 2} W(y)`. -/
theorem covrows_of_row_W_piv (l : List V) (W : V → ℝ) (hW : ∀ x, 0 ≤ W x) :
    ∑ i ∈ SCForest.exX P l, ∑ x ∈ nbH P l i, W x ≤
      ((d : ℝ) + 1) * ∑ v ∈ l.toFinset, ballSum P.GS W 2 v := by
  have hbs0 : ∀ v, 0 ≤ ballSum P.GS W 2 v := fun v => sum_nonneg fun y _ => hW y
  -- `B_i` lies in the radius-2 ball about an adjacent pivot
  have hball : ∀ v i, P.GS.Adj v i → ∑ x ∈ nbH P l i, W x ≤ ballSum P.GS W 2 v := by
    intro v i hvi
    unfold ballSum
    refine sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ => hW y
    intro x hx
    simp only [ballG, mem_filter, mem_univ, true_and]
    simp only [nbH, mem_insert, mem_neighborFinset] at hx
    rcases hx with rfl | hx
    · exact ⟨Walk.cons hvi Walk.nil, by simp⟩
    · exact ⟨Walk.cons hvi (Walk.cons hx.1 Walk.nil), by simp⟩
  have step1 : ∀ i ∈ SCForest.exX P l, ∑ x ∈ nbH P l i, W x ≤
      ∑ v ∈ l.toFinset, if P.GS.Adj v i then ballSum P.GS W 2 v else 0 := by
    intro i hi
    have hi' := hi
    simp only [SCForest.exX, SCForest.extRoots, mem_filter, mem_univ, true_and] at hi'
    obtain ⟨-, v, hv, hvi⟩ := hi'
    refine (hball v i hvi).trans ?_
    have := single_le_sum (f := fun v => if P.GS.Adj v i then ballSum P.GS W 2 v else 0)
      (fun v _ => by split_ifs; exacts [hbs0 v, le_rfl]) hv
    simpa [hvi] using this
  refine (sum_le_sum step1).trans ?_
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun v _ => ?_
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
  have hc : (((SCForest.exX P l).filter (fun i => P.GS.Adj v i)).card : ℝ) ≤ (d : ℝ) + 1 := by
    have h1 : ((SCForest.exX P l).filter (fun i => P.GS.Adj v i)).card ≤
        (P.GS.neighborFinset v).card := by
      refine card_le_card fun i hi => ?_
      rw [mem_filter] at hi
      exact (mem_neighborFinset _ _ _).2 hi.2
    rw [card_neighborFinset_eq_degree] at h1
    have h2 := P.GS_degree_le v
    exact_mod_cast h1.trans h2
  exact mul_le_mul_of_nonneg_right hc (hbs0 v)

/-- **Pivots as prefix values** (step 6): `Σ_{v ∈ l} f(v) ≤ Σ_{j ≤ t} f(v_j)` for the bare path
`l` of a bare-live word of length `t` and `f ≥ 0` (`curVal P f` is `f(v_j)`). -/
theorem covrows_of_row_piv_sum (g : V → ℝ) (hg : ∀ v, 0 ≤ g v) :
    ∀ {t : ℕ} (u : Word d t), P.bareLiveP t u →
      ∑ v ∈ (SCGreen.barePath P u).toFinset, g v ≤
        ∑ j ∈ range (t + 1), SCGreen.preVal (curVal P g) u j
  | 0, u, _ => by
    simp [SCGreen.barePath, SCGreen.preVal, curVal, DirectedProblem.bareRun]
  | t + 1, u, hu => by
    obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 hu
    have hbp : SCGreen.barePath P u = bs.cur :: SCGreen.barePath P (Fin.tail u) := by
      simp only [SCGreen.barePath, hbs]
    have htail := SCGreen.barePath_wpre_tail_live P u hu
    have ih := covrows_of_row_piv_sum g hg (Fin.tail u) htail
    have hlast : SCGreen.preVal (curVal P g) u (t + 1) = g bs.cur := by
      unfold SCGreen.preVal
      rw [dif_pos le_rfl, SCGreen.barePath_wpre_self]
      simp [curVal, hbs]
    have hrest : ∑ j ∈ range (t + 1), SCGreen.preVal (curVal P g) u j =
        ∑ j ∈ range (t + 1), SCGreen.preVal (curVal P g) (Fin.tail u) j := by
      refine sum_congr rfl fun j hj => ?_
      have hj' : j ≤ t := Nat.lt_succ_iff.1 (mem_range.1 hj)
      unfold SCGreen.preVal
      rw [dif_pos (show j ≤ t + 1 by omega), dif_pos hj',
        SCGreen.barePath_wpre_tail u j (by omega) hj']
    rw [hbp, List.toFinset_cons, sum_range_succ, hlast, hrest]
    by_cases hmem : bs.cur ∈ (SCGreen.barePath P (Fin.tail u)).toFinset
    · rw [insert_eq_of_mem hmem]; linarith [hg bs.cur]
    · rw [sum_insert hmem]; linarith

end ext

/-! ## §7. Letter-model plumbing (adapted from `scclkrowsN_rootcost_fixed.lean`) -/

section plumb

variable {d : ℕ}

/-- Prefixes of prefixes. -/
theorem covrows_of_row_wpre_wpre {N t j : ℕ} (w : Word d N) (ht : t ≤ N) (hj : j ≤ t) :
    SCGreen.wpre (SCGreen.wpre w t ht) j hj = SCGreen.wpre w j (hj.trans ht) := by
  funext i
  simp only [SCGreen.wpre]
  congr 1
  apply Fin.ext
  simp only
  omega

/-- Prefixes of bare-live words are bare-live. -/
theorem covrows_of_row_live_wpre {V : Type*} [DecidableEq V] (P : DirectedProblem V d) :
    ∀ {t : ℕ} (u : Word d t), P.bareLiveP t u → ∀ j (hj : j ≤ t),
      P.bareLiveP j (SCGreen.wpre u j hj)
  | 0, u, hu, j, hj => by
    obtain rfl : j = 0 := by omega
    rw [SCGreen.barePath_wpre_self]; exact hu
  | t + 1, u, hu, j, hj => by
    rcases Nat.lt_or_ge j (t + 1) with hlt | hge
    · rw [SCGreen.barePath_wpre_tail u j hj (by omega)]
      exact covrows_of_row_live_wpre P (Fin.tail u) (SCGreen.barePath_wpre_tail_live P u hu) j
        (by omega)
    · obtain rfl : j = t + 1 := by omega
      rw [SCGreen.barePath_wpre_self]; exact hu

open Classical in
/-- `cumSum` as a sum over the strict prefixes. -/
theorem covrows_of_row_cumSum_eq (live : LiveP d) (a : Fn d) : ∀ (N : ℕ) (w : Word d N),
    cumSum live a N w =
      ∑ s ∈ range N, SCGreen.preVal (fun s u => if live s u then a s u else 0) w s
  | 0, w => by simp [cumSum]
  | N + 1, w => by
    rw [Finset.sum_range_succ]
    have ih := covrows_of_row_cumSum_eq live a N (Fin.tail w)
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
theorem covrows_of_row_pt (live : LiveP d) {a : Fn d} {M : ℝ} (hM : UnifRem live a M) {t : ℕ}
    (w : Word d t) (hw : live t w) : a t w ≤ M := by
  have h := hM 1 t w
  simp only [remSum, if_pos hw] at h
  unfold DeletionTree.avgL at h
  simpa using h

/-- A cost norm is nonnegative (the `k = 0` remaining sum vanishes). -/
theorem covrows_of_row_norm_nonneg (live : LiveP d) {a : Fn d} {M : ℝ} (hM : UnifRem live a M) :
    0 ≤ M := by
  have h := hM 0 0 (hroot d)
  simpa [remSum] using h

open Classical in
/-- **The row `j = N`.** The sum of a nonnegative cost over the prefixes `j ≤ t` of a live prefix
is at most `cumSum` (strict prefixes `j < N`) plus the cost norm. -/
theorem covrows_of_row_sum_le (live : LiveP d) {a : Fn d} (ha : ∀ t w, 0 ≤ a t w) {M : ℝ}
    (hM : UnifRem live a M) {N : ℕ} (w : Word d N) (t : ℕ) (ht : t ≤ N)
    (hlive : ∀ j (hj : j ≤ N), j ≤ t → live j (SCGreen.wpre w j hj)) :
    ∑ j ∈ range (t + 1), SCGreen.preVal a w j ≤ cumSum live a N w + M := by
  have hM0 := covrows_of_row_norm_nonneg live hM
  rw [covrows_of_row_cumSum_eq live a N w]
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
      exact covrows_of_row_pt live hM _ (hlive t le_rfl le_rfl)
    linarith

/-- Values on prefixes of a prefix. -/
theorem covrows_of_row_preVal_wpre (F : Fn d) {N t : ℕ} (w : Word d N) (ht : t ≤ N) {j : ℕ}
    (hj : j ≤ t) : SCGreen.preVal F (SCGreen.wpre w t ht) j = SCGreen.preVal F w j := by
  unfold SCGreen.preVal
  rw [dif_pos hj, dif_pos (hj.trans ht), covrows_of_row_wpre_wpre w ht hj]

/-- **Per-cost bound at a prefix.** A nonnegative cost of norm `M ≥ 1` has its sum over the
prefixes `j ≤ t` of a live prefix at most `M (1 + cumSum)`. -/
theorem covrows_of_row_prefix_bound {V : Type*} [DecidableEq V] (P : DirectedProblem V d)
    {F : Fn d} (hF : ∀ t w, 0 ≤ F t w) {M : ℝ} (hU : UnifRem P.bareLiveP F M) (hM1 : 1 ≤ M)
    {N : ℕ} (w : Word d N) (t : ℕ) (ht : t ≤ N) (hlive : P.bareLiveP t (SCGreen.wpre w t ht)) :
    ∑ j ∈ range (t + 1), SCGreen.preVal F (SCGreen.wpre w t ht) j ≤
      M * (1 + cumSum P.bareLiveP F N w) := by
  have h1 : ∑ j ∈ range (t + 1), SCGreen.preVal F (SCGreen.wpre w t ht) j =
      ∑ j ∈ range (t + 1), SCGreen.preVal F w j :=
    sum_congr rfl fun j hj =>
      covrows_of_row_preVal_wpre F w ht (Nat.lt_succ_iff.1 (mem_range.1 hj))
  have h2 := covrows_of_row_sum_le P.bareLiveP hF hU w t ht (fun j hj hjt => by
    have := covrows_of_row_live_wpre P (SCGreen.wpre w t ht) hlive j hjt
    rwa [covrows_of_row_wpre_wpre w ht hjt] at this)
  have hcs : 0 ≤ cumSum P.bareLiveP F N w := by
    rw [covrows_of_row_cumSum_eq]
    refine sum_nonneg fun s _ => ?_
    unfold SCGreen.preVal
    by_cases h1 : s ≤ N
    · rw [dif_pos h1]
      dsimp only
      split_ifs
      · exact hF _ _
      · exact le_rfl
    · rw [dif_neg h1]
  rw [h1]
  nlinarith

end plumb

/-! ## §8. The node -/

/-- **[COVROWS-ASM]** (glue; observing.tex proof of Theorem `covrows`: "For `v ∈ B_i`, `x ∈ B_j` with
`j ≠ i`, the last Green entry is at most `C Gr^H_{≤10r+2}(i,j)` by adjoining a step at each end if
necessary and splicing. Thus the sum over these pairs is `O(Z)`, using (rootcontact) with `w = 0` …
The bound `C(𝖳V')(v)` summed over sources `v ∈ B_i` and `i ∈ X` gives a path cost by (clockmajor),
Lemma `blockrows` and neighbor comparison, since each source is within distance two of a pivot.
Add this cost to `Z`"). Each target `y` lies in at most `d+2` of the `B_j`. Proved form; the type
is verbatim the frozen statement `N.covrows_of_row`. -/
theorem covrows_of_row_proof {d : ℕ} (hd : 2 ≤ d) (hrow : RowStmt d) (hc4 : RootCostStmt d)
    (hball : CostBallStmt d) : CovRowsStmt d := by
  obtain ⟨α, δ, Cq, A, Mr, C, CW, -, -, -, -, -, -, -, hC, hWpot, -, hR⟩ := hrow
  obtain ⟨c₄, C₁₄, C₂₄, hc₄, hC₂₄, H4⟩ := hc4
  obtain ⟨Cb, hCb, HB⟩ := hball 2
  obtain ⟨Kn, hKn, HK⟩ := SCGreen.nbr_bound.{0} hd
  set K : ℝ := max Kn 1 with hKdef
  have hK1 : 1 ≤ K := le_max_right _ _
  set Mw : ℝ := Cb * max CW 0 + 1 with hMwdef
  have hMw1 : 1 ≤ Mw := by have := mul_nonneg hCb (le_max_right CW 0); linarith
  have hMw0 : 0 < Mw := by linarith
  have hcw : 0 < 1 / (2 * Mw) := by positivity
  refine ⟨min c₄ (1 / (2 * Mw)) / 2, max C₁₄ (1 + 1 / (2 * Mw * Real.log 2)),
    ((d : ℝ) + 2) * C * ((d : ℝ) + 1) * Mw + ((d : ℝ) + 2) ^ 3 * C * K ^ 2 * (C₂₄ * 392),
    by positivity, by positivity, ?_⟩
  intro V _ _ P n hn N
  obtain ⟨Zc, hZc, B4⟩ := H4 V P n hn N
  set W : V → ℝ := Wlim P.GS d α δ Cq A Mr with hWdef
  have hW0 : ∀ x, 0 ≤ W x := (hWpot V P.GS (fun v => P.GS_degree_le v)).1
  have hWp : PotLe P.GS d W CW := (hWpot V P.GS (fun v => P.GS_degree_le v)).2
  set a : Fn d := curVal P (ballSum P.GS W 2) with hadef
  have hbs0 : ∀ v, 0 ≤ ballSum P.GS W 2 v := fun v => sum_nonneg fun y _ => hW0 y
  have ha0 : ∀ t w, 0 ≤ a t w := by
    intro t w
    simp only [hadef, curVal]
    split
    · exact hbs0 _
    · exact le_rfl
  have hUa : UnifRem P.bareLiveP a Mw := by
    intro k t w
    refine (HB V P W hW0 CW hWp k t w).trans ?_
    have := mul_le_mul_of_nonneg_left (le_max_left CW 0) hCb
    linarith
  have hZw := SCForest.isCharge_of_unifRem P a ha0 hMw0 hUa N n
  refine ⟨fun w => Zc w + (1 + cumSum P.bareLiveP a N w),
    SCForest.isCharge_add hc₄ hcw hZc hZw, ?_⟩
  intro w t ht hlive mdl hmdl
  -- the exterior at the prefix
  set u := SCGreen.wpre w t ht with hu
  have hl : preP P w t ht = SCGreen.barePath P u := rfl
  rw [hl]
  set l := SCGreen.barePath P u with hldef
  have hKl : ∀ (x x' : V), (SCForest.exH P l).Adj x x' → ∀ (h : ℕ) (y : V),
      SCGreen.greenLe (SCForest.exH P l) d h x y ≤
        K * SCGreen.greenLe (SCForest.exH P l) d (h + 1) x' y := by
    intro x x' hxx' h y
    refine (HK V (SCForest.exH P l) (covrows_of_row_exH_degree P l) x x' hxx' h y).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (SCGreen.greenLe_nonneg _ _ _ _ _)
  have hrow' : ∀ x ∈ ballX P l 1, ∀ U ⊆ (ballX P l 1).erase x,
      ∑ y ∈ U, ncov P.GS (mdl x).2 (mdl x).1 x y ^ 2 ≤
        C * W x + C * ∑ k ∈ range (Fintype.card V + 1), (((2 : ℝ) ^ k)⁻¹) ^ 8 *
          ∑ y ∈ U, SCGreen.greenLe (SCForest.exH P l) d (10 * 2 ^ k) x y :=
    fun x hx U hU => hR V P t u hlive (mdl x).1 (mdl x).2 (hmdl x) x hx U hU
  have hmain := covrows_of_row_prefix P mdl hC hK1 hKl W hrow'
  -- the large-row part
  have hWpart : ∑ i ∈ SCForest.exX P l, ∑ x ∈ nbH P l i, W x ≤
      ((d : ℝ) + 1) * (Mw * (1 + cumSum P.bareLiveP a N w)) := by
    refine (covrows_of_row_W_piv P l W hW0).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (covrows_of_row_piv_sum P (ballSum P.GS W 2) hbs0 u hlive).trans ?_
    exact covrows_of_row_prefix_bound P ha0 hUa hMw1 w t ht hlive
  -- the contact part
  have hCpart : ∑ i ∈ SCForest.exX P l,
        ∑ k ∈ range (Fintype.card V + 1), (((2 : ℝ) ^ k)⁻¹) ^ 8 *
          (((d : ℝ) + 2) * K ^ 2 * ∑ j ∈ (SCForest.exX P l).erase i,
            SCGreen.greenLe (SCForest.exH P l) d (10 * 2 ^ k + 2) i j) ≤
      ((d : ℝ) + 2) * K ^ 2 * (C₂₄ * 392) * Zc w := by
    have hZc1 : 1 ≤ Zc w := hZc.1 w
    have hswap : ∑ i ∈ SCForest.exX P l,
          ∑ k ∈ range (Fintype.card V + 1), (((2 : ℝ) ^ k)⁻¹) ^ 8 *
            (((d : ℝ) + 2) * K ^ 2 * ∑ j ∈ (SCForest.exX P l).erase i,
              SCGreen.greenLe (SCForest.exH P l) d (10 * 2 ^ k + 2) i j) =
        ((d : ℝ) + 2) * K ^ 2 * ∑ k ∈ range (Fintype.card V + 1), (((2 : ℝ) ^ k)⁻¹) ^ 8 *
          ∑ i ∈ SCForest.exX P l, ∑ j ∈ (SCForest.exX P l).erase i,
            SCGreen.greenLe (SCForest.exH P l) d (10 * 2 ^ k + 2) i j := by
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      ring
    rw [hswap]
    have hk : ∀ k ∈ range (Fintype.card V + 1), (((2 : ℝ) ^ k)⁻¹) ^ 8 *
          ∑ i ∈ SCForest.exX P l, ∑ j ∈ (SCForest.exX P l).erase i,
            SCGreen.greenLe (SCForest.exH P l) d (10 * 2 ^ k + 2) i j ≤
        C₂₄ * Zc w * ((((2 : ℝ) ^ k)⁻¹) ^ 8 *
          (((0 : ℕ) : ℝ) + ((10 * 2 ^ k + 2 : ℕ) : ℝ) + 2) ^ 2) := by
      intro k _
      have h1 := covrows_of_row_roots_green_le P l (10 * 2 ^ k + 2)
      have h2 := (B4 w t ht hlive).2.1 0 (10 * 2 ^ k + 2)
      rw [hl] at h2
      have hq : 0 ≤ (((2 : ℝ) ^ k)⁻¹) ^ 8 := by positivity
      calc (((2 : ℝ) ^ k)⁻¹) ^ 8 * ∑ i ∈ SCForest.exX P l, ∑ j ∈ (SCForest.exX P l).erase i,
            SCGreen.greenLe (SCForest.exH P l) d (10 * 2 ^ k + 2) i j
          ≤ (((2 : ℝ) ^ k)⁻¹) ^ 8 * (C₂₄ *
              (((0 : ℕ) : ℝ) + ((10 * 2 ^ k + 2 : ℕ) : ℝ) + 2) ^ 2 * Zc w) :=
            mul_le_mul_of_nonneg_left (h1.trans h2) hq
        _ = C₂₄ * Zc w * ((((2 : ℝ) ^ k)⁻¹) ^ 8 *
              (((0 : ℕ) : ℝ) + ((10 * 2 ^ k + 2 : ℕ) : ℝ) + 2) ^ 2) := by ring
    have hsum := sum_le_sum hk
    rw [← mul_sum] at hsum
    have hgeom := covrows_of_row_geom (Fintype.card V + 1)
    have hCZ : 0 ≤ C₂₄ * Zc w := mul_nonneg hC₂₄ (by linarith)
    have h3 : C₂₄ * Zc w * ∑ k ∈ range (Fintype.card V + 1), (((2 : ℝ) ^ k)⁻¹) ^ 8 *
          (((0 : ℕ) : ℝ) + ((10 * 2 ^ k + 2 : ℕ) : ℝ) + 2) ^ 2 ≤ C₂₄ * Zc w * 392 :=
      mul_le_mul_of_nonneg_left hgeom hCZ
    have hdK : 0 ≤ ((d : ℝ) + 2) * K ^ 2 := by positivity
    calc ((d : ℝ) + 2) * K ^ 2 * ∑ k ∈ range (Fintype.card V + 1), (((2 : ℝ) ^ k)⁻¹) ^ 8 *
          ∑ i ∈ SCForest.exX P l, ∑ j ∈ (SCForest.exX P l).erase i,
            SCGreen.greenLe (SCForest.exH P l) d (10 * 2 ^ k + 2) i j
        ≤ ((d : ℝ) + 2) * K ^ 2 * (C₂₄ * Zc w * 392) :=
          mul_le_mul_of_nonneg_left (hsum.trans h3) hdK
      _ = ((d : ℝ) + 2) * K ^ 2 * (C₂₄ * 392) * Zc w := by ring
  -- combine
  have hZc1 : 1 ≤ Zc w := hZc.1 w
  have hZw1 : 1 ≤ 1 + cumSum P.bareLiveP a N w := hZw.1 w
  have hd0 : (0 : ℝ) ≤ (d : ℝ) + 2 := by positivity
  have hA : 0 ≤ ((d : ℝ) + 2) * C := mul_nonneg hd0 hC
  have hB : 0 ≤ ((d : ℝ) + 2) ^ 2 * C := mul_nonneg (by positivity) hC
  have e1 := mul_le_mul_of_nonneg_left hWpart hA
  have e2 := mul_le_mul_of_nonneg_left hCpart hB
  have hX : 0 ≤ ((d : ℝ) + 2) * C * ((d : ℝ) + 1) * Mw := by positivity
  have hY : 0 ≤ ((d : ℝ) + 2) ^ 3 * C * K ^ 2 * (C₂₄ * 392) := by positivity
  calc rowsQ P l mdl
      ≤ ((d : ℝ) + 2) * C * ∑ i ∈ SCForest.exX P l, ∑ x ∈ nbH P l i, W x +
        ((d : ℝ) + 2) ^ 2 * C * ∑ i ∈ SCForest.exX P l,
          ∑ k ∈ range (Fintype.card V + 1), (((2 : ℝ) ^ k)⁻¹) ^ 8 *
            (((d : ℝ) + 2) * K ^ 2 * ∑ j ∈ (SCForest.exX P l).erase i,
              SCGreen.greenLe (SCForest.exH P l) d (10 * 2 ^ k + 2) i j) := hmain
    _ ≤ ((d : ℝ) + 2) * C * (((d : ℝ) + 1) * (Mw * (1 + cumSum P.bareLiveP a N w))) +
        ((d : ℝ) + 2) ^ 2 * C * (((d : ℝ) + 2) * K ^ 2 * (C₂₄ * 392) * Zc w) :=
          add_le_add e1 e2
    _ = ((d : ℝ) + 2) * C * ((d : ℝ) + 1) * Mw * (1 + cumSum P.bareLiveP a N w) +
        ((d : ℝ) + 2) ^ 3 * C * K ^ 2 * (C₂₄ * 392) * Zc w := by ring
    _ ≤ (((d : ℝ) + 2) * C * ((d : ℝ) + 1) * Mw +
          ((d : ℝ) + 2) ^ 3 * C * K ^ 2 * (C₂₄ * 392)) *
        (Zc w + (1 + cumSum P.bareLiveP a N w)) := by
          nlinarith [mul_nonneg hX (by linarith : (0 : ℝ) ≤ Zc w),
            mul_nonneg hY (by linarith : (0 : ℝ) ≤ 1 + cumSum P.bareLiveP a N w)]

set_option linter.unusedVariables false in
/-- **[COVROWS-ASM]** under its plan name (§11.2; the assembler calls
`NP.covrows_of_row hd hrow hc4 hball (H_charge_union := …)`): signature verbatim from
`frozen/scclkrows/plan/PlanSigs.lean`. The `may_assume` hypothesis `H_charge_union` is not needed
(one cost, `SCForest.isCharge_of_unifRem`, suffices). -/
theorem covrows_of_row {d : ℕ} (hd : 2 ≤ d) (hrow : RowStmt d) (hc4 : RootCostStmt d)
    (hball : CostBallStmt d)
    (H_charge_union : ChargeUnionStmt d) : CovRowsStmt d :=
  covrows_of_row_proof hd hrow hc4 hball

end NP
end SCClkRows
end CritFPTAS

#print axioms CritFPTAS.SCClkRows.NP.covrows_of_row_proof
#print axioms CritFPTAS.SCClkRows.NP.covrows_of_row
