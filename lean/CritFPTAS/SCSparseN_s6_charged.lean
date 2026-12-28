import CritFPTAS.SCSparseDefsPlan
import CritFPTAS.SCSparseAssembly
import CritFPTAS.SCForestCoreBase

/-!
# SPARSE-CORE node [S6] `s6_charged`

`S6Stmt d` (frozen, `SCSparseDefs.lean`), from the frozen interface (C4) = `SCClkRows.RootCostStmt d`
and the `may_assume` nodes [K-ROW] (`KRowStmt d`) and [K-PATH] (`KPathStmt d`).

Source (sparse.md:69–74): "`sup_i k_i^* ≤ C`, `Σ_i(k_i^*)² ≤ CZ`, `Σ_{i≠j}e^{−η|k(i)−k(j)|}K_ij ≤ C_ηZ`.
At depth `r` the contribution to one row is at most `Cd^{−r}` by counting descendants. A directed chord
in (S1) gives a simple exterior path of length `2r+O(1)` between roots at weight within a constant factor
of the indicated one. The path identifies the chord since it contains just one. The total at that depth
is at most `C(1+r)²Z` by (C4). Thus the Euclidean norms are summable in the depth. The time difference
bound follows directly from the last part of (C4)."

Proof. The charge `Z` is the (C4) charge itself.
* Depth levels `k^{=r}_i := k^{(≥r)}_i − k^{(≥r+1)}_i ≥ 0` (`KMat` is antitone in `m`); by [K-ROW]
  (degree bound `sc_exH_degree_le`) `k^{=r}_i ≤ C_r d^{−r}`; by [K-PATH] and (C4) at `(0, 2r+2)`
  (`G_{≤0}(i,·)` is at least the indicator of `i`), `Σ_i k^{=r}_i ≤ C_k rootContact(0,2r+2) ≤
  16 C_k C₂ (r+1)² Z`. Hence `Σ_i (k^{=r}_i)² ≤ C_r d^{−r}·16C_kC₂(r+1)²Z`.
* `k^{(≥m)}_i = Σ_{r<|V|} k^{=m+r}_i` (chord edge depths are `< |V|`, so `K^{(≥M)} = 0` for `M ≥ |V|`);
  Cauchy–Schwarz with the weights `(2/3)^r`, `(3/2)^r` (`Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul`)
  and `d ≥ 2` give `Σ_i (k^{(≥m)}_i)² ≤ 48 S C_r C_k C₂ (m+1)² d^{−m} Z`,
  `S = Σ_r (r+1)²(3/4)^r` (`s6_charged_S`).
* Lag sum: `K⁰_ij ≤ C_k G^H(i,j)` ([K-PATH]), and `lagD` is literally the index of `rootLag`, so
  `Σ_{i,j} q^{lagD}K⁰_ij ≤ C_k Σ_{h ≤ |l|} q^h rootLag(asg,h) ≤ C_kC₂ Z/(1−q)`.

Reused: `SCSparse.sc_exH_degree_le`, `SCSparse.kStar_nonneg` (`SCSparseAssembly`);
`SCForest.N.core_of_f10_aux.depth_lt_card`, `.edgeDepth_le` (`SCForestCoreBase`); adapted (copied, not
imported, LOCAL_WORKFLOW §4c: `scclkrows` node module): `covrows_of_row_one_le_greenLe_zero`,
`covrows_of_row_roots_green_le` (`scclkrowsN_covrows_of_row.lean`); Mathlib
`Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul`, `geom_sum_Ico_le_of_lt_one`,
`summable_pow_mul_geometric_of_norm_lt_one`, `Finset.sum_range_sub'`, `Finset.sum_ite_eq_of_mem`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCSparse
namespace N

open Finset Walks SimpleGraph SCGreen SCForest

/-! ## Depth levels of `K` -/

section levels

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (X : Finset V)

/-- The prefactor `(d²p₀(1−p₀))^{−1}` of `K` is nonnegative. -/
theorem s6_charged_pref_nonneg (d : ℕ) :
    0 ≤ (((d : ℝ) ^ 2 * (1 / ((d : ℝ) + 1)) * (1 - 1 / ((d : ℝ) + 1)))⁻¹) := by
  refine inv_nonneg.2 (mul_nonneg (mul_nonneg (sq_nonneg _) ?_) ?_)
  · positivity
  · rw [sub_nonneg, div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]

/-- `K^{(≥m)}` is antitone in `m`. -/
theorem s6_charged_KMat_succ_le (d : ℕ) (par : V → Option V) (m : ℕ) (i j : V) :
    KMat H X d par (m + 1) i j ≤ KMat H X d par m i j := by
  classical
  unfold KMat
  split_ifs with hij
  · exact le_rfl
  · refine mul_le_mul_of_nonneg_left ?_ (s6_charged_pref_nonneg d)
    refine sum_le_sum_of_subset_of_nonneg ?_
      fun _ _ _ => pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _
    intro xy hxy
    simp only [mem_filter, mem_univ, true_and] at hxy ⊢
    exact ⟨hxy.1, hxy.2.1, hxy.2.2.1, le_trans (Nat.le_succ m) hxy.2.2.2⟩

/-- Chord edge depths are `< |V|`, so `K^{(≥M)} = 0` for `M ≥ |V|`. -/
theorem s6_charged_KMat_eq_zero (d : ℕ) (par : V → Option V) {M : ℕ}
    (hM : Fintype.card V ≤ M) (i j : V) : KMat H X d par M i j = 0 := by
  classical
  unfold KMat
  split_ifs with hij
  · rfl
  · refine mul_eq_zero_of_right _ (sum_eq_zero fun xy hxy => ?_)
    exfalso
    simp only [mem_filter, mem_univ, true_and] at hxy
    obtain ⟨hch, -, -, hle⟩ := hxy
    have hchord : IsChord H X par s(xy.1, xy.2) := by
      unfold chords at hch
      exact (mem_filter.1 hch).2
    have hr : Rooted H X xy.1 := hchord.2.1 xy.1 (Sym2.mem_mk_left _ _)
    have h1 : edgeDepth H X s(xy.1, xy.2) ≤ depth H X xy.1 :=
      SCForest.N.core_of_f10_aux.edgeDepth_le (Sym2.mem_mk_left _ _)
    have h2 : depth H X xy.1 < Fintype.card V := SCForest.N.core_of_f10_aux.depth_lt_card hr
    omega

theorem s6_charged_kStar_eq_zero (d : ℕ) (par : V → Option V) {M : ℕ}
    (hM : Fintype.card V ≤ M) (i : V) : kStar H X d par M i = 0 :=
  sum_eq_zero fun j _ => s6_charged_KMat_eq_zero H X d par hM i j

/-- The depth levels are nonnegative. -/
theorem s6_charged_lev_nonneg (d : ℕ) (par : V → Option V) (r : ℕ) (i : V) :
    0 ≤ kStar H X d par r i - kStar H X d par (r + 1) i := by
  rw [sub_nonneg]
  exact sum_le_sum fun j _ => s6_charged_KMat_succ_le H X d par r i j

/-- Telescoping: `k^{(≥m)}_i = Σ_{r<|V|} k^{=m+r}_i`. -/
theorem s6_charged_kStar_tele (d : ℕ) (par : V → Option V) (m : ℕ) (i : V) :
    kStar H X d par m i = ∑ r ∈ range (Fintype.card V),
      (kStar H X d par (m + r) i - kStar H X d par (m + r + 1) i) := by
  have h := Finset.sum_range_sub' (fun r => kStar H X d par (m + r) i) (Fintype.card V)
  simp only [add_zero, ← add_assoc] at h
  rw [h, s6_charged_kStar_eq_zero H X d par (M := m + Fintype.card V) (by omega) i, sub_zero]

/-- A level row as a sum over the other roots. -/
theorem s6_charged_lev_row (d : ℕ) (par : V → Option V) (r : ℕ) (i : V) :
    kStar H X d par r i - kStar H X d par (r + 1) i =
      ∑ j ∈ X.erase i, (KMat H X d par r i j - KMat H X d par (r + 1) i j) := by
  unfold kStar
  rw [← sum_sub_distrib]
  refine (sum_erase X ?_).symm
  simp [KMat]

/-- **The level sum** from [K-PATH]: `Σ_i k^{=r}_i ≤ C_k Σ_i Σ_{j≠i} G^H_{≤2r+2}(i,j)`. -/
theorem s6_charged_lev_sum [DecidableRel H.Adj] (d : ℕ) (par : V → Option V) (Ck : ℝ)
    (hpath : ∀ i j : V, i ≠ j → ∀ m : ℕ,
      KMat H X d par m i j - KMat H X d par (m + 1) i j ≤ Ck * greenLe H d (2 * m + 2) i j)
    (r : ℕ) :
    ∑ i ∈ X, (kStar H X d par r i - kStar H X d par (r + 1) i) ≤
      Ck * ∑ i ∈ X, ∑ j ∈ X.erase i, greenLe H d (2 * r + 2) i j := by
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [s6_charged_lev_row, mul_sum]
  exact sum_le_sum fun j hj => hpath i j (ne_of_mem_erase hj).symm r

end levels

/-! ## Weighted Cauchy–Schwarz over the depth levels -/

/-- The constant `S = Σ_r (r+1)²(3/4)^r`. -/
def s6_charged_S : ℝ := ∑' r : ℕ, ((r : ℝ) + 1) ^ 2 * (3 / 4 : ℝ) ^ r

theorem s6_charged_summable : Summable (fun r : ℕ => ((r : ℝ) + 1) ^ 2 * (3 / 4 : ℝ) ^ r) := by
  have hn : ‖(3 / 4 : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 2 hn
  have h2 := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num)
  refine Summable.of_nonneg_of_le (fun r => by positivity) (fun r => ?_)
    ((h1.mul_left 2).add (h2.mul_left 2))
  have hq : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ r := by positivity
  have hsq : (0 : ℝ) ≤ ((r : ℝ) - 1) ^ 2 * (3 / 4 : ℝ) ^ r := mul_nonneg (sq_nonneg _) hq
  show ((r : ℝ) + 1) ^ 2 * (3 / 4 : ℝ) ^ r ≤ 2 * ((r : ℝ) ^ 2 * (3 / 4 : ℝ) ^ r) + 2 * (3 / 4 : ℝ) ^ r
  nlinarith [hsq]

theorem s6_charged_S_nonneg : 0 ≤ s6_charged_S :=
  tsum_nonneg fun r => by positivity

/-- **Weighted Cauchy–Schwarz**: levels `a_r ≥ 0` with `a_r ≤ C_r ρ^r` pointwise (`ρ ≤ 1/2`) and
`Σ_i a_r(i) ≤ B(r+1)²` give `Σ_i (Σ_{r<n} a_{m+r}(i))² ≤ 3 S C_r B (m+1)² ρ^m`. -/
theorem s6_charged_sq_levels {ι : Type*} (s : Finset ι) (a : ℕ → ι → ℝ) {ρ Cr B : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 2) (hCr : 0 ≤ Cr) (hB : 0 ≤ B)
    (ha0 : ∀ r i, 0 ≤ a r i) (har : ∀ r i, a r i ≤ Cr * ρ ^ r)
    (has : ∀ r : ℕ, ∑ i ∈ s, a r i ≤ B * ((r : ℝ) + 1) ^ 2) (m n : ℕ) :
    ∑ i ∈ s, (∑ r ∈ range n, a (m + r) i) ^ 2 ≤
      3 * s6_charged_S * Cr * B * ((m : ℝ) + 1) ^ 2 * ρ ^ m := by
  have hgeom : ∑ r ∈ range n, (2 / 3 : ℝ) ^ r ≤ 3 := by
    have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := n) (by norm_num : (0 : ℝ) ≤ 2 / 3)
      (by norm_num)
    rw [← range_eq_Ico] at h
    norm_num at h
    linarith
  have h1 : ∀ i ∈ s, (∑ r ∈ range n, a (m + r) i) ^ 2 ≤
      3 * ∑ r ∈ range n, a (m + r) i ^ 2 * (3 / 2 : ℝ) ^ r := by
    intro i _
    have hsq : ∀ r ∈ range n, a (m + r) i ^ 2 ≤
        (2 / 3 : ℝ) ^ r * (a (m + r) i ^ 2 * (3 / 2 : ℝ) ^ r) := by
      intro r _
      have e : (2 / 3 : ℝ) ^ r * (3 / 2) ^ r = 1 := by rw [← mul_pow]; norm_num
      rw [mul_left_comm, e, mul_one]
    have hcs := sum_sq_le_sum_mul_sum_of_sq_le_mul (range n)
      (f := fun r => (2 / 3 : ℝ) ^ r) (g := fun r => a (m + r) i ^ 2 * (3 / 2 : ℝ) ^ r)
      (r := fun r => a (m + r) i) (fun r _ => by positivity) (fun r _ => by positivity) hsq
    exact le_trans hcs (mul_le_mul_of_nonneg_right hgeom (sum_nonneg fun r _ => by positivity))
  have h2 : ∀ r ∈ range n, ∑ i ∈ s, a (m + r) i ^ 2 ≤
      Cr * ρ ^ (m + r) * (B * (((m + r : ℕ) : ℝ) + 1) ^ 2) := by
    intro r _
    calc ∑ i ∈ s, a (m + r) i ^ 2 ≤ ∑ i ∈ s, Cr * ρ ^ (m + r) * a (m + r) i := by
          refine sum_le_sum fun i _ => ?_
          rw [sq]
          exact mul_le_mul_of_nonneg_right (har _ i) (ha0 _ i)
      _ = Cr * ρ ^ (m + r) * ∑ i ∈ s, a (m + r) i := by rw [mul_sum]
      _ ≤ Cr * ρ ^ (m + r) * (B * (((m + r : ℕ) : ℝ) + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left (has (m + r)) (by positivity)
  have h3 : ∀ r ∈ range n,
      (3 / 2 : ℝ) ^ r * (Cr * ρ ^ (m + r) * (B * (((m + r : ℕ) : ℝ) + 1) ^ 2)) ≤
        Cr * B * ((m : ℝ) + 1) ^ 2 * ρ ^ m * (((r : ℝ) + 1) ^ 2 * (3 / 4 : ℝ) ^ r) := by
    intro r _
    have hq : (3 / 2 : ℝ) ^ r * ρ ^ r ≤ (3 / 4 : ℝ) ^ r := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) r
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have hmr : (((m + r : ℕ) : ℝ) + 1) ^ 2 ≤ ((m : ℝ) + 1) ^ 2 * ((r : ℝ) + 1) ^ 2 := by
      push_cast
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith [mul_nonneg hm0 hr0]) 2
    have e : (3 / 2 : ℝ) ^ r * (Cr * ρ ^ (m + r) * (B * (((m + r : ℕ) : ℝ) + 1) ^ 2)) =
        Cr * B * ρ ^ m * (((3 / 2 : ℝ) ^ r * ρ ^ r) * (((m + r : ℕ) : ℝ) + 1) ^ 2) := by
      rw [pow_add]; ring
    rw [e]
    have hCB : 0 ≤ Cr * B * ρ ^ m := by positivity
    calc Cr * B * ρ ^ m * (((3 / 2 : ℝ) ^ r * ρ ^ r) * (((m + r : ℕ) : ℝ) + 1) ^ 2)
        ≤ Cr * B * ρ ^ m * ((3 / 4 : ℝ) ^ r * (((m : ℝ) + 1) ^ 2 * ((r : ℝ) + 1) ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ hCB
          exact mul_le_mul hq hmr (by positivity) (by positivity)
      _ = Cr * B * ((m : ℝ) + 1) ^ 2 * ρ ^ m * (((r : ℝ) + 1) ^ 2 * (3 / 4 : ℝ) ^ r) := by ring
  calc ∑ i ∈ s, (∑ r ∈ range n, a (m + r) i) ^ 2
      ≤ ∑ i ∈ s, 3 * ∑ r ∈ range n, a (m + r) i ^ 2 * (3 / 2 : ℝ) ^ r := sum_le_sum h1
    _ = 3 * ∑ r ∈ range n, (3 / 2 : ℝ) ^ r * ∑ i ∈ s, a (m + r) i ^ 2 := by
        rw [← mul_sum]
        congr 1
        rw [sum_comm]
        refine sum_congr rfl fun r _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by ring
    _ ≤ 3 * ∑ r ∈ range n,
          Cr * B * ((m : ℝ) + 1) ^ 2 * ρ ^ m * (((r : ℝ) + 1) ^ 2 * (3 / 4 : ℝ) ^ r) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun r hr => le_trans
          (mul_le_mul_of_nonneg_left (h2 r hr) (by positivity)) (h3 r hr)) (by norm_num)
    _ = 3 * (Cr * B * ((m : ℝ) + 1) ^ 2 * ρ ^ m) *
          ∑ r ∈ range n, ((r : ℝ) + 1) ^ 2 * (3 / 4 : ℝ) ^ r := by
        rw [← mul_sum]; ring
    _ ≤ 3 * (Cr * B * ((m : ℝ) + 1) ^ 2 * ρ ^ m) * s6_charged_S := by
        refine mul_le_mul_of_nonneg_left
          (s6_charged_summable.sum_le_tsum _ fun r _ => by positivity) (by positivity)
    _ = 3 * s6_charged_S * Cr * B * ((m : ℝ) + 1) ^ 2 * ρ ^ m := by ring

/-! ## (C4) consumer lemmas -/

section c4

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- `G_{≤0}(i,i) ≥ 1` (the trivial path; adapted from `SCClkRows.covrows_of_row_one_le_greenLe_zero`,
`scclkrowsN_covrows_of_row.lean`). -/
theorem s6_charged_one_le_greenLe_zero (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    1 ≤ SCGreen.greenLe G d 0 i i := by
  unfold SCGreen.greenLe
  have hnil : (⟨Walk.nil, Walk.IsPath.nil⟩ : G.Path i i) ∈
      (univ : Finset (G.Path i i)).filter (fun p => p.1.length ≤ 0) := by simp
  refine le_trans ?_ (single_le_sum (f := fun p : G.Path i i => ((d : ℝ)⁻¹) ^ p.1.length)
    (fun _ _ => pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _) hnil)
  simp

/-- `Σ_{i∈X} Σ_{y∈X∖{i}} G^H_{≤h}(i,y) ≤ rootContact(0, h)` (adapted from
`SCClkRows.covrows_of_row_roots_green_le`, `scclkrowsN_covrows_of_row.lean`). -/
theorem s6_charged_roots_green_le (P : DirectedProblem V d) (l : List V) (h : ℕ) :
    ∑ i ∈ exX P l, ∑ y ∈ (exX P l).erase i, SCGreen.greenLe (exH P l) d h i y ≤
      SCClkRows.rootContact P l 0 h := by
  unfold SCClkRows.rootContact
  refine sum_le_sum fun i _ => ?_
  have hS0 : 0 ≤ ∑ y ∈ (exX P l).erase i, SCGreen.greenLe (exH P l) d h i y :=
    sum_nonneg fun _ _ => SCGreen.greenLe_nonneg _ _ _ _ _
  calc ∑ y ∈ (exX P l).erase i, SCGreen.greenLe (exH P l) d h i y
      ≤ SCGreen.greenLe (exH P l) d 0 i i *
          ∑ y ∈ (exX P l).erase i, SCGreen.greenLe (exH P l) d h i y :=
        le_mul_of_one_le_left hS0 (s6_charged_one_le_greenLe_zero _ i)
    _ ≤ ∑ x, SCGreen.greenLe (exH P l) d 0 i x *
          ∑ y ∈ (exX P l).erase i, SCGreen.greenLe (exH P l) d h x y :=
        single_le_sum (f := fun x => SCGreen.greenLe (exH P l) d 0 i x *
          ∑ y ∈ (exX P l).erase i, SCGreen.greenLe (exH P l) d h x y)
          (fun x _ => mul_nonneg (SCGreen.greenLe_nonneg _ _ _ _ _)
            (sum_nonneg fun _ _ => SCGreen.greenLe_nonneg _ _ _ _ _)) (mem_univ i)

/-- `lagD ≤ |l|`. -/
theorem s6_charged_lagD_lt (l : List V) (asg : V → V) (i j : V) :
    lagD l asg i j < l.length + 1 := by
  unfold lagD pivIdx
  omega

/-- **The lag sum** from [K-PATH] and the last part of (C4):
`Σ_{i,j∈X} q^{lagD}K⁰_ij ≤ C_kC₂Z/(1−q)`. -/
theorem s6_charged_lag (P : DirectedProblem V d) (l : List V) (par : V → Option V) (asg : V → V)
    {q Ck C₂ Zw : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hCk : 0 ≤ Ck) (hCZ : 0 ≤ C₂ * Zw)
    (hpath : ∀ i j : V, i ≠ j →
      KMat (exH P l) (exX P l) d par 0 i j ≤ Ck * greenFn (exH P l) d i j)
    (hlag : ∀ h : ℕ, SCClkRows.rootLag P l asg h ≤ C₂ * Zw) :
    ∑ i ∈ exX P l, ∑ j ∈ exX P l, q ^ lagD l asg i j * KMat (exH P l) (exX P l) d par 0 i j ≤
      Ck * C₂ / (1 - q) * Zw := by
  have hc : ∑ h ∈ range (l.length + 1), q ^ h * SCClkRows.rootLag P l asg h =
      ∑ i ∈ exX P l, ∑ j ∈ (exX P l).erase i, q ^ lagD l asg i j * greenFn (exH P l) d i j := by
    calc ∑ h ∈ range (l.length + 1), q ^ h * SCClkRows.rootLag P l asg h
        = ∑ h ∈ range (l.length + 1), ∑ i ∈ exX P l, ∑ j ∈ (exX P l).erase i,
            (if lagD l asg i j = h then q ^ h * greenFn (exH P l) d i j else 0) := by
          refine sum_congr rfl fun h _ => ?_
          unfold SCClkRows.rootLag
          rw [mul_sum]
          refine sum_congr rfl fun i _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun j _ => ?_
          unfold lagD
          split_ifs <;> simp
      _ = ∑ i ∈ exX P l, ∑ h ∈ range (l.length + 1), ∑ j ∈ (exX P l).erase i,
            (if lagD l asg i j = h then q ^ h * greenFn (exH P l) d i j else 0) := sum_comm
      _ = ∑ i ∈ exX P l, ∑ j ∈ (exX P l).erase i, ∑ h ∈ range (l.length + 1),
            (if lagD l asg i j = h then q ^ h * greenFn (exH P l) d i j else 0) :=
          sum_congr rfl fun i _ => sum_comm
      _ = _ := by
          refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
          exact sum_ite_eq_of_mem _ _ (fun h => q ^ h * greenFn (exH P l) d i j)
            (mem_range.2 (s6_charged_lagD_lt l asg i j))
  have hgeom : ∑ h ∈ range (l.length + 1), q ^ h ≤ 1 / (1 - q) := by
    have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := l.length + 1) hq0 hq1
    rw [← range_eq_Ico, pow_zero] at h
    exact h
  have hK0 : ∀ i, KMat (exH P l) (exX P l) d par 0 i i = 0 := fun i => by simp [KMat]
  calc ∑ i ∈ exX P l, ∑ j ∈ exX P l, q ^ lagD l asg i j * KMat (exH P l) (exX P l) d par 0 i j
      = ∑ i ∈ exX P l, ∑ j ∈ (exX P l).erase i,
          q ^ lagD l asg i j * KMat (exH P l) (exX P l) d par 0 i j :=
        sum_congr rfl fun i _ => (sum_erase _ (by rw [hK0, mul_zero])).symm
    _ ≤ ∑ i ∈ exX P l, ∑ j ∈ (exX P l).erase i,
          Ck * (q ^ lagD l asg i j * greenFn (exH P l) d i j) := by
        refine sum_le_sum fun i _ => sum_le_sum fun j hj => ?_
        calc q ^ lagD l asg i j * KMat (exH P l) (exX P l) d par 0 i j
            ≤ q ^ lagD l asg i j * (Ck * greenFn (exH P l) d i j) :=
              mul_le_mul_of_nonneg_left (hpath i j (ne_of_mem_erase hj).symm) (pow_nonneg hq0 _)
          _ = Ck * (q ^ lagD l asg i j * greenFn (exH P l) d i j) := by ring
    _ = Ck * ∑ h ∈ range (l.length + 1), q ^ h * SCClkRows.rootLag P l asg h := by
        rw [hc, mul_sum]
        exact sum_congr rfl fun i _ => by rw [mul_sum]
    _ ≤ Ck * ∑ h ∈ range (l.length + 1), q ^ h * (C₂ * Zw) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun h _ => ?_) hCk
        exact mul_le_mul_of_nonneg_left (hlag h) (pow_nonneg hq0 _)
    _ = Ck * (C₂ * Zw) * ∑ h ∈ range (l.length + 1), q ^ h := by
        rw [← sum_mul]; ring
    _ ≤ Ck * (C₂ * Zw) * (1 / (1 - q)) :=
        mul_le_mul_of_nonneg_left hgeom (mul_nonneg hCk hCZ)
    _ = Ck * C₂ / (1 - q) * Zw := by ring

end c4

/-! ## The node -/

/-- **[S6]** (sparse.md:69–74): "`sup_i k_i^* ≤ C`, `Σ_i(k_i^*)² ≤ CZ`,
`Σ_{i≠j}e^{−η|k(i)−k(j)|}K_ij ≤ C_ηZ`. At depth `r` the contribution to one row is at most `Cd^{−r}` by
counting descendants. A directed chord in (S1) gives a simple exterior path of length `2r+O(1)` between
roots at weight within a constant factor of the indicated one. The path identifies the chord since it
contains just one. The total at that depth is at most `C(1+r)²Z` by (C4). Thus the Euclidean norms are
summable in the depth. The time difference bound follows directly from the last part of (C4)."
Interface: (C4) = `SCClkRows.RootCostStmt d` (CLOCKS-ROWS, frozen v1). May assume: [K-ROW], [K-PATH]. -/
theorem s6_charged {d : ℕ} (hd : 2 ≤ d) (hC4 : SCClkRows.RootCostStmt d)
    (H_krow : KRowStmt d)
    (H_kpath : KPathStmt d) :
    S6Stmt d := by
  obtain ⟨c, C₁, C₂, hc, hC₂, hC4'⟩ := hC4
  obtain ⟨Cr, hCr, hrow⟩ := H_krow
  obtain ⟨Ck, hCk, hpath⟩ := H_kpath
  have hS := s6_charged_S_nonneg
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hρ0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg d)
  have hρ : (d : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) hd2
  refine ⟨c, C₁, 48 * s6_charged_S * Cr * Ck * C₂ + Ck * C₂, hc, by positivity, ?_⟩
  intro V _ _ P n hn N
  obtain ⟨Z, hZ, hZb⟩ := hC4' V P n hn N
  refine ⟨Z, hZ, fun w t ht hlive => ?_⟩
  intro l par hpar
  obtain ⟨-, hcont0, hlag0⟩ := hZb w t ht hlive
  have hcont : ∀ a h : ℕ, SCClkRows.rootContact P l a h ≤ C₂ * ((a : ℝ) + h + 2) ^ 2 * Z w :=
    hcont0
  have hZ0 : 0 ≤ Z w := le_trans zero_le_one (hZ.1 w)
  have hpathl := hpath V (exH P l) (exX P l) par hpar
  refine ⟨fun m => ?_, fun asg hasg q hq0 hq1 => ?_⟩
  · -- the depth-resolved square sum
    have hrowl := hrow V (exH P l) (exX P l) par (sc_exH_degree_le P l) hpar
    have hB : 0 ≤ 16 * Ck * C₂ * Z w := by positivity
    have has : ∀ r : ℕ, ∑ i ∈ exX P l,
        (kStar (exH P l) (exX P l) d par r i - kStar (exH P l) (exX P l) d par (r + 1) i) ≤
          16 * Ck * C₂ * Z w * ((r : ℝ) + 1) ^ 2 := by
      intro r
      have h1 := s6_charged_lev_sum (exH P l) (exX P l) d par Ck
        (fun i j hij m => (hpathl i j hij).2 m) r
      have h2 := s6_charged_roots_green_le P l (2 * r + 2)
      have h3 := hcont 0 (2 * r + 2)
      refine le_trans h1 (le_trans (mul_le_mul_of_nonneg_left h2 hCk)
        (le_trans (mul_le_mul_of_nonneg_left h3 hCk) ?_))
      have hcast : (((0 : ℕ) : ℝ) + ((2 * r + 2 : ℕ) : ℝ) + 2) = 2 * (r : ℝ) + 4 := by
        push_cast; ring
      rw [hcast]
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      have hsq : (2 * (r : ℝ) + 4) ^ 2 ≤ 16 * ((r : ℝ) + 1) ^ 2 := by nlinarith
      have hCCZ : 0 ≤ Ck * C₂ * Z w := by positivity
      have := mul_le_mul_of_nonneg_left hsq hCCZ
      calc Ck * (C₂ * (2 * (r : ℝ) + 4) ^ 2 * Z w) = Ck * C₂ * Z w * (2 * (r : ℝ) + 4) ^ 2 := by
            ring
        _ ≤ Ck * C₂ * Z w * (16 * ((r : ℝ) + 1) ^ 2) := this
        _ = 16 * Ck * C₂ * Z w * ((r : ℝ) + 1) ^ 2 := by ring
    have hmain := s6_charged_sq_levels (exX P l)
      (fun r i => kStar (exH P l) (exX P l) d par r i - kStar (exH P l) (exX P l) d par (r + 1) i)
      hρ0 hρ hCr hB
      (fun r i => s6_charged_lev_nonneg (exH P l) (exX P l) d par r i)
      (fun r i => le_trans (by linarith [kStar_nonneg (exH P l) (exX P l) d par (r + 1) i])
        (hrowl r i))
      has m (Fintype.card V)
    have hT : 0 ≤ Ck * C₂ * (((m : ℝ) + 1) ^ 2 * ((d : ℝ)⁻¹) ^ m * Z w) := by positivity
    calc ∑ i ∈ exX P l, kStar (exH P l) (exX P l) d par m i ^ 2
        = ∑ i ∈ exX P l, (∑ r ∈ range (Fintype.card V),
            (kStar (exH P l) (exX P l) d par (m + r) i -
              kStar (exH P l) (exX P l) d par (m + r + 1) i)) ^ 2 := by
          refine sum_congr rfl fun i _ => ?_
          rw [← s6_charged_kStar_tele]
      _ ≤ 3 * s6_charged_S * Cr * (16 * Ck * C₂ * Z w) * ((m : ℝ) + 1) ^ 2 * ((d : ℝ)⁻¹) ^ m :=
          hmain
      _ ≤ (48 * s6_charged_S * Cr * Ck * C₂ + Ck * C₂) * ((m : ℝ) + 1) ^ 2 * ((d : ℝ)⁻¹) ^ m *
            Z w := by
          nlinarith [hT]
  · -- the lag sum
    have hlag : ∀ h : ℕ, SCClkRows.rootLag P l asg h ≤ C₂ * Z w := hlag0 asg hasg
    have hL := s6_charged_lag P l par asg hq0 hq1 hCk (mul_nonneg hC₂ hZ0)
      (fun i j hij => (hpathl i j hij).1) hlag
    refine le_trans hL (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right ?_ (sub_nonneg.2 hq1.le)) hZ0)
    have : 0 ≤ 48 * s6_charged_S * Cr * Ck * C₂ := by positivity
    linarith

end N

/-- **[S6]** under the name requested by the round-1 task (`s6_charged_proof`, namespace `SCSparse`, as
`krow_proof`, `kpath_proof`): the implication from the frozen interface (C4) and the `may_assume` nodes
[K-ROW], [K-PATH] (explicit hypotheses, verbatim `PlanSigs.lean:20`) to the frozen `S6Stmt d`. -/
theorem s6_charged_proof {d : ℕ} (hd : 2 ≤ d) (hC4 : SCClkRows.RootCostStmt d)
    (H_krow : KRowStmt d)
    (H_kpath : KPathStmt d) :
    S6Stmt d :=
  N.s6_charged hd hC4 H_krow H_kpath

end SCSparse
end CritFPTAS
