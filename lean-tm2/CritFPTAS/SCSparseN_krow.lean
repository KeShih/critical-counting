import CritFPTAS.SCSparseDefsPlan
import CritFPTAS.SCSparseAssembly
import CritFPTAS.SCArmsFinal
import CritFPTAS.SCForestCoreBase

/-!
# SPARSE-CORE node [K-ROW] `krow` (PROVED)

Frozen statement: `KRowStmt d` (`SCSparseDefs.lean:421`), template `theorem krow {d : ℕ} (hd : 2 ≤ d) :
KRowStmt d` (`SCSparseNodes.lean:36`); `may_assume = []`. Source (sparse.md:72): "At depth `r` the
contribution to one row is at most `Cd^{−r}` by counting descendants."

**Proof.** Group the directed chords `xy` counted by `kStar m i = Σ_{j∈X} K^{(≥m)}_ij` by their tail `x`:

* `K^{(≥m)}_ij ≤ c₀ Σ_{xy ∈ T, i(y) = j} d^{−(r(x)+r(y)+1)}` where `T` = directed chords with `i(x) = i` and
  `r_{xy} ≥ m`, and `c₀ = (d²p₀(1−p₀))^{−1}` is the prefactor of `KMat` (`K_ii = 0 ≤ …`);
* summing over `j ∈ X` the fibres `i(y) = j` are disjoint: `≤ c₀ Σ_{xy∈T} d^{−(r(x)+r(y)+1)}`
  (`Finset.sum_fiberwise_le_sum_of_sum_fiber_nonneg`);
* `r(x) ≤ r(y)+1` along the chord edge (`SCForest.N.core_of_f10_aux.depth_adj`), so each weight is
  `≤ d^{−2r(x)}`, and `r(x) ≥ min(r(x), r(y)) = r_{xy} ≥ m`;
* at most `d+1` chords per tail (`krow_pairs`, adapted from `SCArms.N.a7_unus_root_pairs`), and at most
  `(d+1)d^k` vertices of tree `i` at depth `k` (root theorem `SCArms.geo_desc hd : GeoDescStmt d`, bridge
  `SCArms.N.a7_unus_armAt_depth`; `krow_tree_tail`, adapted from `SCArms.N.a7_unus_tree_sum`), so the sum is
  `≤ (d+1)² Σ_{k≥m} d^{−k} ≤ 2(d+1)²d^{−m}` (`krow_geom_tail`, from `SCArms.N.a7_unus_geom`).

The constant is `C = c₀ · 2(d+1)²`, a function of `d` alone (chosen before every other input).

Reused: `SCArms.geo_desc`, `SCArms.N.a7_unus_geom`, `a7_unus_treeRoot_mem`, `a7_unus_depth_of_mem`,
`a7_unus_armAt_depth`, `a7_unus_chordPair` (root modules `SCArmsFinal`, `SCArmsN_a7_unus`);
`SCForest.N.core_of_f10_aux.depth_adj` (root `SCForestCoreBase`); Mathlib
`Finset.sum_fiberwise_le_sum_of_sum_fiber_nonneg`, `Finset.sum_fiberwise_of_maps_to`, `Finset.sum_image`,
`Finset.card_le_card_of_injOn`, `pow_le_pow_of_le_one`. Helpers are prefixed `krow_`.
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

noncomputable section

namespace CritFPTAS
namespace SCSparse

open Finset SimpleGraph SCForest SCArms

/-- `Σ_{k∈T} d^{−k} ≤ 2d^{−m}` when every `k ∈ T` is `≥ m` (the geometric tail; from
`SCArms.N.a7_unus_geom` after the shift `k ↦ k − m`). -/
lemma krow_geom_tail {d : ℕ} (hd : 2 ≤ d) (m : ℕ) (T : Finset ℕ) (hT : ∀ k ∈ T, m ≤ k) :
    ∑ k ∈ T, ((d : ℝ)⁻¹) ^ k ≤ 2 * ((d : ℝ)⁻¹) ^ m := by
  have hdi0 : 0 ≤ (d : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  have hsplit : ∀ k ∈ T, ((d : ℝ)⁻¹) ^ k = ((d : ℝ)⁻¹) ^ m * ((d : ℝ)⁻¹) ^ (k - m) := by
    intro k hk
    rw [← pow_add, Nat.add_sub_cancel' (hT k hk)]
  rw [sum_congr rfl hsplit, ← mul_sum]
  have hinj : Set.InjOn (fun k => k - m) (T : Set ℕ) := by
    intro a ha b hb hab
    have h1 := hT a ha
    have h2 := hT b hb
    simp only at hab
    omega
  have himg := sum_image (f := fun j => ((d : ℝ)⁻¹) ^ j) hinj
  rw [← himg]
  calc ((d : ℝ)⁻¹) ^ m * ∑ j ∈ T.image (fun k => k - m), ((d : ℝ)⁻¹) ^ j
      ≤ ((d : ℝ)⁻¹) ^ m * 2 :=
        mul_le_mul_of_nonneg_left (N.a7_unus_geom hd _) (pow_nonneg hdi0 _)
    _ = 2 * ((d : ℝ)⁻¹) ^ m := by ring

/-- The vertices of one tree at depth `≥ m` weigh `Σ d^{−2r(x)} ≤ 2(d+1)d^{−m}` ("by counting
descendants", `GeoDescStmt`; adapted from `SCArms.N.a7_unus_tree_sum`). Stated for any finset `R` of
such vertices (no decidability in the statement). -/
lemma krow_tree_tail {d : ℕ} (hd : 2 ≤ d) (H_geo_desc : GeoDescStmt d)
    {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {X : Finset V} {par : V → Option V} (hdeg : ∀ v, H.degree v ≤ d + 1)
    (hpar : IsBFSForest H X par) {i : V} {m : ℕ} (R : Finset V)
    (hR : ∀ x ∈ R, Rooted H X x ∧ treeRoot H X par x = i ∧ m ≤ depth H X x) :
    ∑ x ∈ R, ((d : ℝ)⁻¹) ^ (2 * depth H X x) ≤ 2 * ((d : ℝ) + 1) * ((d : ℝ)⁻¹) ^ m := by
  classical
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hdi0 : 0 ≤ (d : ℝ)⁻¹ := inv_nonneg.2 hd0.le
  rcases R.eq_empty_or_nonempty with hRe | ⟨x₀, hx₀⟩
  · rw [hRe, sum_empty]
    positivity
  have hi : i ∈ X := by
    obtain ⟨h1, h2, -⟩ := hR x₀ hx₀
    rw [← h2]
    exact N.a7_unus_treeRoot_mem hpar _ x₀ h1 rfl
  rw [← sum_fiberwise_of_maps_to (t := R.image (depth H X)) (g := depth H X)
    (fun x hx => mem_image_of_mem _ hx)]
  have hlev : ∀ k ∈ R.image (depth H X),
      ∑ x ∈ R.filter (fun x => depth H X x = k), ((d : ℝ)⁻¹) ^ (2 * depth H X x) ≤
        ((d : ℝ) + 1) * ((d : ℝ)⁻¹) ^ k := by
    intro k _
    have hcard := H_geo_desc V H X par hdeg hpar i k
    rw [N.a7_unus_depth_of_mem hi, zero_add] at hcard
    have hc : ((R.filter (fun x => depth H X x = k)).card : ℝ) ≤ ((d : ℝ) + 1) * (d : ℝ) ^ k := by
      refine le_trans (Nat.cast_le.2 (card_le_card ?_)) hcard
      intro x hx
      obtain ⟨hxR, hxk⟩ := mem_filter.1 hx
      obtain ⟨hxr, hxt, -⟩ := hR x hxR
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨hxr, hxk, ?_⟩
      rw [← hxk, N.a7_unus_armAt_depth, hxt]
    have hpow : (d : ℝ) ^ k * ((d : ℝ)⁻¹) ^ (2 * k) = ((d : ℝ)⁻¹) ^ k := by
      rw [two_mul, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hd0.ne', one_pow, one_mul]
    calc ∑ x ∈ R.filter (fun x => depth H X x = k), ((d : ℝ)⁻¹) ^ (2 * depth H X x)
        = ((R.filter (fun x => depth H X x = k)).card : ℝ) * ((d : ℝ)⁻¹) ^ (2 * k) := by
          rw [sum_congr rfl (fun x hx => by rw [(mem_filter.1 hx).2]), sum_const, nsmul_eq_mul]
      _ ≤ (((d : ℝ) + 1) * (d : ℝ) ^ k) * ((d : ℝ)⁻¹) ^ (2 * k) :=
          mul_le_mul_of_nonneg_right hc (pow_nonneg hdi0 _)
      _ = ((d : ℝ) + 1) * ((d : ℝ) ^ k * ((d : ℝ)⁻¹) ^ (2 * k)) := by ring
      _ = ((d : ℝ) + 1) * ((d : ℝ)⁻¹) ^ k := by rw [hpow]
  have hge : ∀ k ∈ R.image (depth H X), m ≤ k := by
    intro k hk
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hk
    exact (hR x hx).2.2
  calc ∑ k ∈ R.image (depth H X), ∑ x ∈ R.filter (fun x => depth H X x = k),
        ((d : ℝ)⁻¹) ^ (2 * depth H X x)
      ≤ ∑ k ∈ R.image (depth H X), ((d : ℝ) + 1) * ((d : ℝ)⁻¹) ^ k := sum_le_sum hlev
    _ = ((d : ℝ) + 1) * ∑ k ∈ R.image (depth H X), ((d : ℝ)⁻¹) ^ k := by rw [mul_sum]
    _ ≤ ((d : ℝ) + 1) * (2 * ((d : ℝ)⁻¹) ^ m) :=
        mul_le_mul_of_nonneg_left (krow_geom_tail hd m _ hge) (by positivity)
    _ = 2 * ((d : ℝ) + 1) * ((d : ℝ)⁻¹) ^ m := by ring

/-- Directed edges of one tree with tail depth `≥ m` weigh `Σ d^{−2r(x)} ≤ 2(d+1)²d^{−m}`: at most `d+1`
edges per tail, and `krow_tree_tail` (adapted from `SCArms.N.a7_unus_root_pairs`). -/
lemma krow_pairs {d : ℕ} (hd : 2 ≤ d) (H_geo_desc : GeoDescStmt d)
    {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {X : Finset V} {par : V → Option V} (hdeg : ∀ v, H.degree v ≤ d + 1)
    (hpar : IsBFSForest H X par) {i : V} {m : ℕ} (T : Finset (V × V))
    (hT : ∀ xy ∈ T, H.Adj xy.1 xy.2 ∧ Rooted H X xy.1 ∧ treeRoot H X par xy.1 = i ∧
      m ≤ depth H X xy.1) :
    ∑ xy ∈ T, ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1) ≤ 2 * ((d : ℝ) + 1) ^ 2 * ((d : ℝ)⁻¹) ^ m := by
  classical
  have hdi0 : 0 ≤ (d : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  set R := T.image Prod.fst with hR
  rw [← sum_fiberwise_of_maps_to (t := R) (g := Prod.fst) (fun xy hxy => mem_image_of_mem _ hxy)]
  have hfib : ∀ x ∈ R, ∑ xy ∈ T.filter (fun xy => xy.1 = x), ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1) ≤
      ((d : ℝ) + 1) * ((d : ℝ)⁻¹) ^ (2 * depth H X x) := by
    intro x _
    rw [sum_congr rfl (fun xy hxy => by rw [(mem_filter.1 hxy).2]), sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hdi0 _)
    have hc : (T.filter (fun xy => xy.1 = x)).card ≤ (H.neighborFinset x).card := by
      refine card_le_card_of_injOn Prod.snd (fun xy hxy => ?_) (fun xy hxy xy' hxy' h => ?_)
      · have hxy2 := mem_filter.1 (mem_coe.1 hxy)
        have hadj := (hT xy hxy2.1).1
        rw [hxy2.2] at hadj
        exact mem_coe.2 ((mem_neighborFinset _ _ _).2 hadj)
      · have h1 := (mem_filter.1 (mem_coe.1 hxy)).2
        have h2 := (mem_filter.1 (mem_coe.1 hxy')).2
        exact Prod.ext (h1.trans h2.symm) h
    rw [card_neighborFinset_eq_degree] at hc
    have : ((T.filter (fun xy => xy.1 = x)).card : ℝ) ≤ ((d + 1 : ℕ) : ℝ) :=
      by exact_mod_cast le_trans hc (hdeg x)
    push_cast at this
    exact this
  have hRp : ∀ x ∈ R, Rooted H X x ∧ treeRoot H X par x = i ∧ m ≤ depth H X x := by
    intro x hx
    obtain ⟨xy, hxy, rfl⟩ := mem_image.1 hx
    exact (hT xy hxy).2
  calc ∑ x ∈ R, ∑ xy ∈ T.filter (fun xy => xy.1 = x), ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1)
      ≤ ∑ x ∈ R, ((d : ℝ) + 1) * ((d : ℝ)⁻¹) ^ (2 * depth H X x) := sum_le_sum hfib
    _ = ((d : ℝ) + 1) * ∑ x ∈ R, ((d : ℝ)⁻¹) ^ (2 * depth H X x) := by rw [mul_sum]
    _ ≤ ((d : ℝ) + 1) * (2 * ((d : ℝ) + 1) * ((d : ℝ)⁻¹) ^ m) :=
        mul_le_mul_of_nonneg_left (krow_tree_tail hd H_geo_desc hdeg hpar R hRp) (by positivity)
    _ = 2 * ((d : ℝ) + 1) ^ 2 * ((d : ℝ)⁻¹) ^ m := by ring

/-- The prefactor `c₀ = (d²p₀(1−p₀))^{−1}` of `KMat` is nonnegative. -/
lemma krow_c0_nonneg (d : ℕ) :
    0 ≤ (((d : ℝ) ^ 2 * (1 / ((d : ℝ) + 1)) * (1 - 1 / ((d : ℝ) + 1)))⁻¹) := by
  refine inv_nonneg.2 (mul_nonneg (mul_nonneg (sq_nonneg _) ?_) ?_)
  · positivity
  · rw [sub_nonneg, div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]

/-- **[K-ROW]** (sparse.md:72): "At depth `r` the contribution to one row is at most `Cd^{−r}` by
counting descendants." The frozen type of `krow` (`SCSparseNodes.lean:36`), `KRowStmt d`
(`SCSparseDefs.lean:421`); constant `C = c₀ · 2(d+1)²`. -/
theorem krow_proof {d : ℕ} (hd : 2 ≤ d) : KRowStmt d := by
  have hc₀0 := krow_c0_nonneg d
  refine ⟨(((d : ℝ) ^ 2 * (1 / ((d : ℝ) + 1)) * (1 - 1 / ((d : ℝ) + 1)))⁻¹) *
    (2 * ((d : ℝ) + 1) ^ 2), mul_nonneg hc₀0 (by positivity), ?_⟩
  intro V _ _ H _ X par hdeg hpar m i
  classical
  have hdi0 : 0 ≤ (d : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  have hdi1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ d by omega))
  set c₀ : ℝ := (((d : ℝ) ^ 2 * (1 / ((d : ℝ) + 1)) * (1 - 1 / ((d : ℝ) + 1)))⁻¹) with hc₀
  set T : Finset (V × V) := univ.filter (fun xy => s(xy.1, xy.2) ∈ chords H X par ∧
    treeRoot H X par xy.1 = i ∧ m ≤ edgeDepth H X s(xy.1, xy.2)) with hT
  set w : V × V → ℝ := fun xy => ((d : ℝ)⁻¹) ^ (depth H X xy.1 + depth H X xy.2 + 1) with hw
  have hw0 : ∀ xy, 0 ≤ w xy := fun _ => pow_nonneg hdi0 _
  -- one row entry: the fibre `i(y) = j` of `T`
  have hrow : ∀ j, KMat H X d par m i j ≤
      c₀ * ∑ xy ∈ T.filter (fun xy => treeRoot H X par xy.2 = j), w xy := by
    intro j
    unfold KMat
    split_ifs with hij
    · exact mul_nonneg hc₀0 (sum_nonneg fun xy _ => hw0 xy)
    · refine mul_le_mul_of_nonneg_left ?_ hc₀0
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun xy _ _ => hw0 xy)
      intro xy hxy
      simp only [mem_filter, mem_univ, true_and] at hxy
      simp only [hT, mem_filter, mem_univ, true_and]
      exact ⟨⟨hxy.1, hxy.2.1, hxy.2.2.2⟩, hxy.2.2.1⟩
  -- the fibres over `j ∈ X` are disjoint
  have hsum : ∑ j ∈ X, ∑ xy ∈ T.filter (fun xy => treeRoot H X par xy.2 = j), w xy ≤
      ∑ xy ∈ T, w xy :=
    sum_fiberwise_le_sum_of_sum_fiber_nonneg (fun j _ => sum_nonneg fun xy _ => hw0 xy)
  -- chord facts
  have hTmem : ∀ xy ∈ T, H.Adj xy.1 xy.2 ∧ Rooted H X xy.1 ∧ Rooted H X xy.2 ∧
      treeRoot H X par xy.1 = i ∧ m ≤ depth H X xy.1 ∧ m ≤ depth H X xy.2 := by
    intro xy hxy
    simp only [hT, mem_filter, mem_univ, true_and] at hxy
    obtain ⟨hch, hti, hm⟩ := hxy
    have hcp : xy ∈ chordPairs H X par := mem_filter.2 ⟨mem_univ _, hch⟩
    obtain ⟨hadj, hrx, hry⟩ := N.a7_unus_chordPair hcp
    simp only [edgeDepth, Sym2.lift_mk] at hm
    exact ⟨hadj, hrx, hry, hti, le_trans hm (min_le_left _ _), le_trans hm (min_le_right _ _)⟩
  -- each weight is at most `d^{−2r(x)}`
  have hwle : ∑ xy ∈ T, w xy ≤ ∑ xy ∈ T, ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1) := by
    refine sum_le_sum fun xy hxy => ?_
    obtain ⟨hadj, -, hry, -, -, -⟩ := hTmem xy hxy
    have hlip := SCForest.N.core_of_f10_aux.depth_adj hadj hry
    exact pow_le_pow_of_le_one hdi0 hdi1 (by omega)
  have hpairs : ∑ xy ∈ T, ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1) ≤
      2 * ((d : ℝ) + 1) ^ 2 * ((d : ℝ)⁻¹) ^ m :=
    krow_pairs hd (SCArms.geo_desc hd) hdeg hpar T fun xy hxy =>
      let h := hTmem xy hxy
      ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  calc kStar H X d par m i = ∑ j ∈ X, KMat H X d par m i j := rfl
    _ ≤ ∑ j ∈ X, c₀ * ∑ xy ∈ T.filter (fun xy => treeRoot H X par xy.2 = j), w xy :=
        sum_le_sum fun j _ => hrow j
    _ = c₀ * ∑ j ∈ X, ∑ xy ∈ T.filter (fun xy => treeRoot H X par xy.2 = j), w xy := by
        rw [mul_sum]
    _ ≤ c₀ * ∑ xy ∈ T, w xy := mul_le_mul_of_nonneg_left hsum hc₀0
    _ ≤ c₀ * ∑ xy ∈ T, ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1) := mul_le_mul_of_nonneg_left hwle hc₀0
    _ ≤ c₀ * (2 * ((d : ℝ) + 1) ^ 2 * ((d : ℝ)⁻¹) ^ m) := mul_le_mul_of_nonneg_left hpairs hc₀0
    _ = c₀ * (2 * ((d : ℝ) + 1) ^ 2) * ((d : ℝ)⁻¹) ^ m := by ring

namespace N

/-- **[K-ROW]** `N.krow` (sparse.md:72: "At depth `r` the contribution to one row is at most `Cd^{−r}` by
counting descendants"), the round-1 node-file name (report §12.2; signature `PlanSigs.lean:12`, verbatim);
`may_assume = []`. -/
theorem krow {d : ℕ} (hd : 2 ≤ d) :
    KRowStmt d :=
  krow_proof hd

end N

end SCSparse
end CritFPTAS
