import CritFPTAS.SCArmsDefsPlan
import CritFPTAS.SCArmsAssembly

/-!
# SC-ARMS sub-node [A7-UNUS] `a7_unus`: proof (`N.a7_unus`, the frozen type `A7UnusStmt d`)

arms.md:130 "Broken ordinary arms were already paid in (A1). Exceptional roots cost a constant each by
counting descendants. A chord with a deleted endpoint is either within one step of `D`, or incident to an
initially deleted exceptional root. This adds at most `C_L Z` by (S2) and the bound on exceptional
roots"; arms.md:20 "In particular the nominal cost of all broken ordinary arms is charged since one of
their points has distance at most one from `D`". Frozen statement: `A7UnusStmt`
(`SCArmsDefsPlan.lean:412`, sha256 `805de1f548c528563601b50dfcefbfb7fa00340f3f1ee38b9d4ba15f554049f8`);
template theorem `a7_unus` (`SCArmsSubNodes.lean:97`). Signature: `PlanSigs.lean:73` (the `may_assume`
binder `H_geo_desc : GeoDescStmt d`).

**Proof.** Each unusable incidence `(x, y)` whose root `i(x)` is not in `Y ∖ Y'` weighs
`d^{−2r(x)} ≤ g₁ + g₂ + g₃` (`a7_unus_pt`), where

* `g₁ = 1_{i(x) ∈ X∖Y} d^{−2r(x)}` (an exceptional root): if `i(x) ∉ Y'` then `i(x) ∉ Y`, and
  `i(x) ∈ X` (`a7_unus_treeRoot_mem`);
* `g₂ = E⁻¹ ×` the `a1Sum` summand of `(x, y)`, `E = exp(κ d^{−2b}) − 1`
  (`d^{−2b} = exp(−(b log d)·2)`): if `i(x) ∈ Y'` and some arm vertex or `y` is outside `J` because
  it is in `D` or adjacent to an occupied `D` vertex, then an arm vertex (that vertex, or `x` itself
  when it is `y`) is within distance `2` of `D`, so `Σ_{v∈Γ_x} t(v) ≥ d^{−2b}` and the bracket of the
  `a1Sum` summand is `≥ E` (`alphaArm_nonneg`, `expDistWt_nonneg`, `A ≥ 0`);
* `g₃ = 1_{r_e ≤ 1} d^{−2r_e}`, `e = s(x, y)`: the remaining cause is a zero activity, which happens
  only at a root with `u = 1` (`a7_unus_mem_of_act_zero`); the arm's own root is in `Y'` (positive
  activity, `a7_unus_act_ne_zero`), and a root on the arm is the arm's root
  (`a7_unus_armAt_eq_root`), so it is `y ∈ X` and `r_e = 0`.

Summing over all chord incidences: `Σ g₁ ≤ 2(d+1)² #(X∖Y)` (`a7_unus_root_pairs`: at most `d+1`
incidences per vertex, at most `(d+1)d^k` vertices at depth `k` below a root by `H_geo_desc`, and
`Σ_k d^{−k} ≤ 2`); `Σ g₂ = E⁻¹ a1Sum`; `Σ g₃ ≤ 2 lowW 1` (two incidences per chord). The constant is
`C = E⁻¹ + 2 + 2(d+1)²`, chosen after `a, b, κ` and before every other input.

`may_assume`: `geo_desc` only. Imports: the sorry-free `SCArmsDefsPlan` and `SCArmsAssembly`
(`expDistWt_nonneg`, `alphaArm_nonneg`). Helpers are prefixed `a7_unus_`.
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

noncomputable section

namespace CritFPTAS
namespace SCArms
namespace N

open Finset SimpleGraph SCForest

section a7_unus_helpers

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} {X : Finset V}
  {par : V → Option V}

/-! ### Depths, roots and arms of a breadth-first forest -/

lemma a7_unus_depth_spec {x : V} (hx : Rooted H X x) :
    ∃ i ∈ X, ∃ p : H.Walk x i, p.length = depth H X x := by
  obtain ⟨i₀, hi₀, hr⟩ := hx
  have hne : {r : ℕ | ∃ i ∈ X, ∃ p : H.Walk x i, p.length = r}.Nonempty :=
    ⟨_, i₀, hi₀, hr.some, rfl⟩
  exact Nat.sInf_mem hne

lemma a7_unus_depth_of_mem {i : V} (hi : i ∈ X) : depth H X i = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨i, hi, Walk.nil, rfl⟩)

lemma a7_unus_mem_of_depth_zero {x : V} (hx : Rooted H X x) (h0 : depth H X x = 0) :
    x ∈ X := by
  obtain ⟨i, hi, p, hp⟩ := a7_unus_depth_spec hx
  rw [h0] at hp
  have := Walk.eq_of_length_eq_zero hp
  subst this
  exact hi

lemma a7_unus_rooted_of_adj {x y : V} (hx : Rooted H X x) (hxy : H.Adj y x) :
    Rooted H X y := by
  obtain ⟨i, hi, hr⟩ := hx
  exact ⟨i, hi, hxy.reachable.trans hr⟩

/-- The root of a rooted vertex lies in `X`. -/
lemma a7_unus_treeRoot_mem (hpar : IsBFSForest H X par) :
    ∀ (n : ℕ) (x : V), Rooted H X x → depth H X x = n → treeRoot H X par x ∈ X
  | 0, x, hx, h0 => by
    have htr : treeRoot H X par x = x := by simp [treeRoot, h0]
    rw [htr]
    exact a7_unus_mem_of_depth_zero hx h0
  | n + 1, x, hx, hn => by
    have hxX : x ∉ X := fun h => by rw [a7_unus_depth_of_mem h] at hn; omega
    obtain ⟨p, hp, hadj, hdep⟩ := (hpar x).1 ⟨hx, hxX⟩
    have htr : treeRoot H X par x = treeRoot H X par p := by
      unfold treeRoot
      rw [← hdep, Function.iterate_succ_apply]
      simp [hp]
    rw [htr]
    exact a7_unus_treeRoot_mem hpar n p (a7_unus_rooted_of_adj hx hadj.symm) (by omega)

lemma a7_unus_armAt_zero (x : V) : armAt H X par x 0 = x := by
  simp [armAt]

lemma a7_unus_mem_armSet_self (x : V) : x ∈ armSet H X par x :=
  mem_image.2 ⟨0, mem_range.2 (Nat.succ_pos _), a7_unus_armAt_zero x⟩

lemma a7_unus_armAt_depth (x : V) : armAt H X par x (depth H X x) = treeRoot H X par x := by
  simp [armAt, treeRoot]

/-- A vertex of `X` on the arm of `x` is the root of `x` (roots have no parent). -/
lemma a7_unus_armAt_eq_root (hpar : IsBFSForest H X par) {x : V} {k : ℕ}
    (hk : armAt H X par x k ∈ X) : armAt H X par x k = treeRoot H X par x := by
  have hfix : (fun y => (par y).getD y) (armAt H X par x k) = armAt H X par x k := by
    simp [(hpar _).2 (Or.inl hk)]
  have h1 : treeRoot H X par x =
      (fun y => (par y).getD y)^[depth H X x - min k (depth H X x)] (armAt H X par x k) := by
    unfold treeRoot armAt
    rw [← Function.iterate_add_apply,
      show depth H X x - min k (depth H X x) + min k (depth H X x) = depth H X x by omega]
  rw [h1, Function.iterate_fixed (f := fun y => (par y).getD y) hfix]

/-- A chord incidence is an edge between rooted vertices. -/
lemma a7_unus_chordPair {xy : V × V} (h : xy ∈ chordPairs H X par) :
    H.Adj xy.1 xy.2 ∧ Rooted H X xy.1 ∧ Rooted H X xy.2 := by
  classical
  have h1 : s(xy.1, xy.2) ∈ chords H X par := (mem_filter.1 h).2
  have h2 : IsChord H X par s(xy.1, xy.2) := (mem_filter.1 h1).2
  obtain ⟨he, hr, _⟩ := h2
  exact ⟨(mem_edgeSet H).1 he, hr _ (Sym2.mem_mk_left _ _), hr _ (Sym2.mem_mk_right _ _)⟩

/-! ### Distances to `D` and the conditioned graph `J` -/

lemma a7_unus_setEDist_le {v z : V} {B : Finset V} (hz : z ∈ B) :
    setEDist H v B ≤ H.edist v z := by
  unfold setEDist
  exact Finset.inf_le (f := fun z => H.edist v z) hz

/-- A neighbour of a vertex within distance `1` of `B` is within distance `2`. -/
lemma a7_unus_setEDist_adj {x y : V} {B : Finset V} (hxy : H.Adj x y)
    (hy : setEDist H y B ≤ 1) : setEDist H x B ≤ 2 := by
  have hne : B.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h
    simp [setEDist] at hy
  obtain ⟨z, hz, hzeq⟩ := Finset.exists_mem_eq_inf B hne (fun z => H.edist y z)
  have hyz : H.edist y z ≤ 1 := by
    have : setEDist H y B = H.edist y z := hzeq
    rw [← this]
    exact hy
  calc setEDist H x B ≤ H.edist x z := a7_unus_setEDist_le hz
    _ ≤ H.edist x y + H.edist y z := SimpleGraph.edist_triangle
    _ ≤ 1 + 1 := add_le_add (le_of_eq (edist_eq_one_iff_adj.2 hxy)) hyz
    _ = 2 := by norm_num

/-- `t(v) ≥ e^{−2κ}` within distance `2`. -/
lemma a7_unus_expDistWt_ge {κ : ℝ} (hκ : 0 ≤ κ) {v : V} {B : Finset V}
    (h : setEDist H v B ≤ 2) : Real.exp (-κ * 2) ≤ expDistWt H κ v B := by
  have hne : setEDist H v B ≠ ⊤ := ne_top_of_le_ne_top (by simp) h
  unfold expDistWt
  rw [if_neg hne]
  apply Real.exp_le_exp.2
  have h2 : (setEDist H v B).toNat ≤ 2 := ENat.toNat_le_of_le_natCast (n := 2) (by simpa using h)
  have : ((setEDist H v B).toNat : ℝ) ≤ 2 := by exact_mod_cast h2
  nlinarith

/-- A vertex outside `J` is within distance `1` of `D`, or has activity zero. -/
lemma a7_unus_not_mem_jSet [DecidableRel H.Adj] {act : V → ℝ} {D ω : Finset V} {v : V}
    (hv : v ∉ jSet H act D ω) : setEDist H v D ≤ 1 ∨ act v = 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  apply hv
  simp only [jSet, mem_filter, mem_univ, true_and]
  refine ⟨fun hD => ?_, h2, fun z hz _ hadj => ?_⟩
  · have := a7_unus_setEDist_le (H := H) (v := v) hD
    rw [SimpleGraph.edist_self] at this
    exact absurd (le_trans this (by simp)) (not_le.2 h1)
  · have := a7_unus_setEDist_le (H := H) (v := v) hz
    rw [edist_eq_one_iff_adj.2 hadj] at this
    exact absurd this (not_le.2 h1)

/-! ### Activities -/

lemma a7_unus_mem_of_act_zero {d : ℕ} (hd : 2 ≤ d) {u : V → ℝ} {v : V}
    (h : extAct d X u v = 0) : v ∈ X := by
  by_contra hv
  unfold extAct at h
  rw [if_neg hv] at h
  exact (lamc_pos hd).ne' h

lemma a7_unus_act_ne_zero {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a) {u : V → ℝ} {v : V}
    (hv : v ∈ X) (h0 : 0 ≤ u v) (h1 : u v ≤ 1 - a) : extAct d X u v ≠ 0 := by
  unfold extAct rootAct
  rw [if_pos hv]
  have hl := lamc_pos hd
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hden : 0 < 1 + u v / ((d : ℝ) - 1) := by
    have : 0 ≤ u v / ((d : ℝ) - 1) := div_nonneg h0 hd1.le
    linarith
  have hnum : 0 < lamc d * (1 - u v) := mul_pos hl (by linarith)
  exact (div_pos hnum hden).ne'

end a7_unus_helpers

/-! ### Counting -/

/-- `Σ_{k∈T} d^{−k} ≤ 2` for `d ≥ 2`. -/
lemma a7_unus_geom {d : ℕ} (hd : 2 ≤ d) (T : Finset ℕ) :
    ∑ k ∈ T, ((d : ℝ)⁻¹) ^ k ≤ 2 := by
  obtain ⟨N, hN⟩ : ∃ N, T ⊆ range N := ⟨T.sup id + 1, fun r hr => mem_range.2
    (Nat.lt_succ_of_le (le_sup (f := id) hr))⟩
  have hdi0 : 0 ≤ (d : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  have hdi : (d : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by exact_mod_cast hd)
  calc ∑ k ∈ T, ((d : ℝ)⁻¹) ^ k ≤ ∑ k ∈ range N, ((d : ℝ)⁻¹) ^ k :=
        sum_le_sum_of_subset_of_nonneg hN (fun k _ _ => pow_nonneg hdi0 _)
    _ ≤ ∑ k ∈ range N, (1 / (2 : ℝ)) ^ k :=
        sum_le_sum fun k _ => pow_le_pow_left₀ hdi0 hdi k
    _ ≤ 2 := sum_geometric_two_le N

/-- One tree weighs `Σ_{x : i(x) = i} d^{−2r(x)} ≤ 2(d+1)` ("by counting descendants",
`H_geo_desc`). -/
lemma a7_unus_tree_sum {d : ℕ} (hd : 2 ≤ d) (H_geo_desc : GeoDescStmt d)
    {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {X : Finset V} {par : V → Option V} (hdeg : ∀ v, H.degree v ≤ d + 1)
    (hpar : IsBFSForest H X par) {i : V} (hi : i ∈ X)
    [DecidablePred (fun x => Rooted H X x ∧ treeRoot H X par x = i)] :
    ∑ x ∈ univ.filter (fun x => Rooted H X x ∧ treeRoot H X par x = i),
      ((d : ℝ)⁻¹) ^ (2 * depth H X x) ≤ 2 * ((d : ℝ) + 1) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hdi0 : 0 ≤ (d : ℝ)⁻¹ := inv_nonneg.2 hd0.le
  set R := univ.filter (fun x => Rooted H X x ∧ treeRoot H X par x = i) with hR
  rw [← sum_fiberwise_of_maps_to (t := R.image (depth H X)) (g := depth H X)
    (fun x hx => mem_image_of_mem _ hx)]
  have hlev : ∀ k ∈ R.image (depth H X),
      ∑ x ∈ R.filter (fun x => depth H X x = k), ((d : ℝ)⁻¹) ^ (2 * depth H X x) ≤
        ((d : ℝ) + 1) * ((d : ℝ)⁻¹) ^ k := by
    intro k _
    have hcard := H_geo_desc V H X par hdeg hpar i k
    rw [a7_unus_depth_of_mem hi, zero_add] at hcard
    have hc : ((R.filter (fun x => depth H X x = k)).card : ℝ) ≤ ((d : ℝ) + 1) * (d : ℝ) ^ k := by
      refine le_trans (Nat.cast_le.2 (card_le_card ?_)) hcard
      intro x hx
      simp only [hR, mem_filter, mem_univ, true_and] at hx ⊢
      obtain ⟨⟨hxr, hxt⟩, hxk⟩ := hx
      refine ⟨hxr, hxk, ?_⟩
      rw [← hxk, a7_unus_armAt_depth, hxt]
    have hpow : (d : ℝ) ^ k * ((d : ℝ)⁻¹) ^ (2 * k) = ((d : ℝ)⁻¹) ^ k := by
      rw [two_mul, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hd0.ne', one_pow, one_mul]
    calc ∑ x ∈ R.filter (fun x => depth H X x = k), ((d : ℝ)⁻¹) ^ (2 * depth H X x)
        = ((R.filter (fun x => depth H X x = k)).card : ℝ) * ((d : ℝ)⁻¹) ^ (2 * k) := by
          rw [sum_congr rfl (fun x hx => by rw [(mem_filter.1 hx).2]), sum_const, nsmul_eq_mul]
      _ ≤ (((d : ℝ) + 1) * (d : ℝ) ^ k) * ((d : ℝ)⁻¹) ^ (2 * k) :=
          mul_le_mul_of_nonneg_right hc (pow_nonneg hdi0 _)
      _ = ((d : ℝ) + 1) * ((d : ℝ) ^ k * ((d : ℝ)⁻¹) ^ (2 * k)) := by ring
      _ = ((d : ℝ) + 1) * ((d : ℝ)⁻¹) ^ k := by rw [hpow]
  calc ∑ k ∈ R.image (depth H X), ∑ x ∈ R.filter (fun x => depth H X x = k),
        ((d : ℝ)⁻¹) ^ (2 * depth H X x)
      ≤ ∑ k ∈ R.image (depth H X), ((d : ℝ) + 1) * ((d : ℝ)⁻¹) ^ k := sum_le_sum hlev
    _ = ((d : ℝ) + 1) * ∑ k ∈ R.image (depth H X), ((d : ℝ)⁻¹) ^ k := by rw [mul_sum]
    _ ≤ ((d : ℝ) + 1) * 2 := mul_le_mul_of_nonneg_left (a7_unus_geom hd _) (by positivity)
    _ = 2 * ((d : ℝ) + 1) := by ring

/-- The chord incidences of one tree weigh `≤ 2(d+1)²` ("Exceptional roots cost a constant each by
counting descendants"): at most `d+1` incidences per vertex, and `a7_unus_tree_sum`. -/
lemma a7_unus_root_pairs {d : ℕ} (hd : 2 ≤ d) (H_geo_desc : GeoDescStmt d)
    {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {X : Finset V} {par : V → Option V} (hdeg : ∀ v, H.degree v ≤ d + 1)
    (hpar : IsBFSForest H X par) {i : V} (hi : i ∈ X) :
    ∑ xy ∈ (chordPairs H X par).filter (fun xy => treeRoot H X par xy.1 = i),
      ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1) ≤ 2 * ((d : ℝ) + 1) ^ 2 := by
  classical
  have hdi0 : 0 ≤ (d : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  set T := (chordPairs H X par).filter (fun xy => treeRoot H X par xy.1 = i) with hT
  set R := univ.filter (fun x => Rooted H X x ∧ treeRoot H X par x = i) with hR
  have hmaps : ∀ xy ∈ T, xy.1 ∈ R := by
    intro xy hxy
    obtain ⟨hc, ht⟩ := mem_filter.1 hxy
    exact mem_filter.2 ⟨mem_univ _, (a7_unus_chordPair hc).2.1, ht⟩
  rw [← sum_fiberwise_of_maps_to (t := R) (g := Prod.fst) hmaps]
  have hfib : ∀ x ∈ R, ∑ xy ∈ T.filter (fun xy => xy.1 = x), ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1) ≤
      ((d : ℝ) + 1) * ((d : ℝ)⁻¹) ^ (2 * depth H X x) := by
    intro x _
    rw [sum_congr rfl (fun xy hxy => by rw [(mem_filter.1 hxy).2]), sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hdi0 _)
    have hc : (T.filter (fun xy => xy.1 = x)).card ≤ (H.neighborFinset x).card := by
      refine card_le_card_of_injOn Prod.snd (fun xy hxy => ?_) (fun xy hxy xy' hxy' h => ?_)
      · have hxy2 := mem_filter.1 (mem_coe.1 hxy)
        have hadj := (a7_unus_chordPair (mem_filter.1 hxy2.1).1).1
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
  calc ∑ x ∈ R, ∑ xy ∈ T.filter (fun xy => xy.1 = x), ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1)
      ≤ ∑ x ∈ R, ((d : ℝ) + 1) * ((d : ℝ)⁻¹) ^ (2 * depth H X x) := sum_le_sum hfib
    _ = ((d : ℝ) + 1) * ∑ x ∈ R, ((d : ℝ)⁻¹) ^ (2 * depth H X x) := by rw [mul_sum]
    _ ≤ ((d : ℝ) + 1) * (2 * ((d : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (a7_unus_tree_sum hd H_geo_desc hdeg hpar hi) (by positivity)
    _ = 2 * ((d : ℝ) + 1) ^ 2 := by ring

/-- Each chord has at most two incidences: `Σ_{(x,y)} φ(s(x,y)) ≤ 2 Σ_e φ(e)` for `φ ≥ 0`
(adapted from the proof of `a2_low_proof`, `SCArmsN_a2_low.lean`). -/
lemma a7_unus_pairs_le_two {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    (X : Finset V) (par : V → Option V) (φ : Sym2 V → ℝ) (hφ0 : ∀ e, 0 ≤ φ e) :
    ∑ xy ∈ chordPairs H X par, φ s(xy.1, xy.2) ≤ 2 * ∑ e ∈ chords H X par, φ e := by
  classical
  calc ∑ xy ∈ chordPairs H X par, φ s(xy.1, xy.2)
      = ∑ e ∈ chords H X par, ∑ xy ∈ (chordPairs H X par).filter
          (fun xy => s(xy.1, xy.2) = e), φ s(xy.1, xy.2) :=
        (sum_fiberwise_of_maps_to (fun xy hxy => (mem_filter.1 hxy).2) _).symm
    _ ≤ ∑ e ∈ chords H X par, 2 * φ e := by
        refine sum_le_sum fun e _ => ?_
        rw [sum_congr rfl (fun xy hxy => by rw [(mem_filter.1 hxy).2]), sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (hφ0 _)
        induction e using Sym2.ind with
        | mk a b =>
          have hsub : (chordPairs H X par).filter (fun xy => s(xy.1, xy.2) = s(a, b)) ⊆
              {(a, b), (b, a)} := by
            intro xy hxy
            have := (mem_filter.1 hxy).2
            rw [Sym2.eq_iff] at this
            rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact mem_insert.2 (Or.inl (Prod.ext h1 h2))
            · exact mem_insert.2 (Or.inr (mem_singleton.2 (Prod.ext h1 h2)))
          have hc := le_trans (card_le_card hsub) (card_insert_le _ _)
          rw [card_singleton] at hc
          exact_mod_cast hc
    _ = 2 * ∑ e ∈ chords H X par, φ e := by rw [mul_sum]

/-! ### The pointwise bound -/

/-- **Pointwise bound** for an unusable incidence `(x, y)` whose root is not an inactive ordinary root:
`d^{−2r(x)} ≤ 1_{i(x)∈X∖Y} d^{−2r(x)} + E⁻¹·[a1Sum summand] + 1_{r_e ≤ 1} d^{−2r_e}`,
`E = exp(κ d^{−2b}) − 1`, `d^{−2b} = exp(−(b log d)·2)`. -/
lemma a7_unus_pt {d : ℕ} (hd : 2 ≤ d) {a b κ : ℝ} (ha : 0 < a) (hb : 0 < b) (hκ : 0 < κ)
    {L : ℕ} {A δ : ℝ} (hA : 0 ≤ A)
    {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {X : Finset V} {par : V → Option V} (hpar : IsBFSForest H X par)
    {Y' Y : Finset V} (hY'Y : Y' ⊆ Y) (hYX : Y ⊆ X) {u : V → ℝ} (hu : LabelsAdm a X Y' Y u)
    {ω : Finset V} {xy : V × V} (hxy : xy ∈ chordPairs H X par)
    (hnu : ¬ Usable H X par (jSet H (extAct d X u) (crowdSet H X par L) ω) Y' xy)
    (hroot : treeRoot H X par xy.1 ∉ Y \ Y') :
    ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1) ≤
      (if treeRoot H X par xy.1 ∈ X \ Y then ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1) else 0) +
      (Real.exp (κ * Real.exp (-(b * Real.log d) * 2)) - 1)⁻¹ *
        (((d : ℝ)⁻¹) ^ (2 * depth H X xy.1) *
          (Real.exp (A * alphaArm H X par δ (ncEnds H X par L) xy.1 xy.2 +
              κ * ∑ v ∈ armSet H X par xy.1,
                expDistWt H (b * Real.log d) v (crowdSet H X par L)) - 1)) +
      (if edgeDepth H X s(xy.1, xy.2) ≤ 1 then
        ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X s(xy.1, xy.2)) else 0) := by
  -- notation-free abbreviations of the three terms and their signs
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hdi0 : 0 ≤ (d : ℝ)⁻¹ := inv_nonneg.2 hd0.le
  have hdi1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ d by omega))
  have hw0 : 0 ≤ ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1) := pow_nonneg hdi0 _
  have hbl : 0 ≤ b * Real.log d :=
    mul_nonneg hb.le (Real.log_nonneg (by exact_mod_cast (show 1 ≤ d by omega)))
  have hE0 : 0 < Real.exp (κ * Real.exp (-(b * Real.log d) * 2)) - 1 := by
    have h1 : 0 < κ * Real.exp (-(b * Real.log d) * 2) := mul_pos hκ (Real.exp_pos _)
    linarith [Real.add_one_lt_exp h1.ne']
  have hSt0 : 0 ≤ ∑ v ∈ armSet H X par xy.1, expDistWt H (b * Real.log d) v (crowdSet H X par L) :=
    sum_nonneg fun v _ => expDistWt_nonneg H _ v _
  have hAα : 0 ≤ A * alphaArm H X par δ (ncEnds H X par L) xy.1 xy.2 :=
    mul_nonneg hA (alphaArm_nonneg H X par δ _ _ _)
  have hbr0 : 0 ≤ Real.exp (A * alphaArm H X par δ (ncEnds H X par L) xy.1 xy.2 +
      κ * ∑ v ∈ armSet H X par xy.1, expDistWt H (b * Real.log d) v (crowdSet H X par L)) - 1 := by
    have : 0 ≤ A * alphaArm H X par δ (ncEnds H X par L) xy.1 xy.2 +
        κ * ∑ v ∈ armSet H X par xy.1, expDistWt H (b * Real.log d) v (crowdSet H X par L) :=
      add_nonneg hAα (mul_nonneg hκ.le hSt0)
    linarith [Real.add_one_le_exp (A * alphaArm H X par δ (ncEnds H X par L) xy.1 xy.2 +
        κ * ∑ v ∈ armSet H X par xy.1, expDistWt H (b * Real.log d) v (crowdSet H X par L))]
  have hg1 : 0 ≤ (if treeRoot H X par xy.1 ∈ X \ Y then ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1)
      else 0) := by split_ifs <;> positivity
  have hg2 : 0 ≤ (Real.exp (κ * Real.exp (-(b * Real.log d) * 2)) - 1)⁻¹ *
        (((d : ℝ)⁻¹) ^ (2 * depth H X xy.1) *
          (Real.exp (A * alphaArm H X par δ (ncEnds H X par L) xy.1 xy.2 +
              κ * ∑ v ∈ armSet H X par xy.1,
                expDistWt H (b * Real.log d) v (crowdSet H X par L)) - 1)) :=
    mul_nonneg (inv_nonneg.2 hE0.le) (mul_nonneg hw0 hbr0)
  have hg3 : 0 ≤ (if edgeDepth H X s(xy.1, xy.2) ≤ 1 then
        ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X s(xy.1, xy.2)) else 0) := by
    split_ifs <;> positivity
  -- the `a1Sum` case: an arm vertex within distance `2` of `D`
  have key_a1 : (∃ v ∈ armSet H X par xy.1, setEDist H v (crowdSet H X par L) ≤ 2) →
      ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1) ≤
        (Real.exp (κ * Real.exp (-(b * Real.log d) * 2)) - 1)⁻¹ *
        (((d : ℝ)⁻¹) ^ (2 * depth H X xy.1) *
          (Real.exp (A * alphaArm H X par δ (ncEnds H X par L) xy.1 xy.2 +
              κ * ∑ v ∈ armSet H X par xy.1,
                expDistWt H (b * Real.log d) v (crowdSet H X par L)) - 1)) := by
    rintro ⟨v, hv, hvD⟩
    have ht : Real.exp (-(b * Real.log d) * 2) ≤
        ∑ w ∈ armSet H X par xy.1, expDistWt H (b * Real.log d) w (crowdSet H X par L) :=
      le_trans (a7_unus_expDistWt_ge hbl hvD)
        (single_le_sum (f := fun w => expDistWt H (b * Real.log d) w (crowdSet H X par L))
          (fun w _ => expDistWt_nonneg H _ w _) hv)
    have hexp : Real.exp (κ * Real.exp (-(b * Real.log d) * 2)) - 1 ≤
        Real.exp (A * alphaArm H X par δ (ncEnds H X par L) xy.1 xy.2 +
          κ * ∑ v ∈ armSet H X par xy.1,
            expDistWt H (b * Real.log d) v (crowdSet H X par L)) - 1 := by
      have : κ * Real.exp (-(b * Real.log d) * 2) ≤
          A * alphaArm H X par δ (ncEnds H X par L) xy.1 xy.2 +
            κ * ∑ v ∈ armSet H X par xy.1,
              expDistWt H (b * Real.log d) v (crowdSet H X par L) := by
        have := mul_le_mul_of_nonneg_left ht hκ.le
        linarith
      linarith [Real.exp_le_exp.2 this]
    calc ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1)
        = (Real.exp (κ * Real.exp (-(b * Real.log d) * 2)) - 1)⁻¹ *
            (((d : ℝ)⁻¹) ^ (2 * depth H X xy.1) *
              (Real.exp (κ * Real.exp (-(b * Real.log d) * 2)) - 1)) := by
          rw [eq_comm, inv_mul_eq_iff_eq_mul₀ hE0.ne']
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hw0)
          (inv_nonneg.2 hE0.le)
  obtain ⟨hadj, hxr, _⟩ := a7_unus_chordPair hxy
  by_cases hrY' : treeRoot H X par xy.1 ∈ Y'
  · -- the root is an active ordinary root: some arm vertex or `y` is outside `J`
    have hnot : ¬ (xy.1 ∈ jSet H (extAct d X u) (crowdSet H X par L) ω ∧
        xy.2 ∈ jSet H (extAct d X u) (crowdSet H X par L) ω ∧
        armSet H X par xy.1 ⊆ jSet H (extAct d X u) (crowdSet H X par L) ω) :=
      fun h => hnu ⟨h.1, h.2.1, h.2.2, hrY'⟩
    have hrX : treeRoot H X par xy.1 ∈ X := hYX (hY'Y hrY')
    have hract : extAct d X u (treeRoot H X par xy.1) ≠ 0 :=
      a7_unus_act_ne_zero hd ha hrX (hu.1 _ hrY').1 (hu.1 _ hrY').2
    by_cases hyJ : xy.2 ∈ jSet H (extAct d X u) (crowdSet H X par L) ω
    · -- an arm vertex is outside `J`
      obtain ⟨v, hv, hvJ⟩ : ∃ v ∈ armSet H X par xy.1,
          v ∉ jSet H (extAct d X u) (crowdSet H X par L) ω := by
        by_contra hcon
        push Not at hcon
        exact hnot ⟨hcon _ (a7_unus_mem_armSet_self _), hyJ, fun v hv => hcon v hv⟩
      rcases a7_unus_not_mem_jSet hvJ with h | h
      · have := key_a1 ⟨v, hv, le_trans h (by norm_num)⟩
        linarith
      · -- zero activity on the arm: only at the arm's own root, which has positive activity
        exfalso
        have hvX := a7_unus_mem_of_act_zero hd h
        obtain ⟨k, _, rfl⟩ := mem_image.1 hv
        rw [a7_unus_armAt_eq_root hpar hvX] at h
        exact hract h
    · rcases a7_unus_not_mem_jSet hyJ with h | h
      · -- `y` within distance `1` of `D`: `x` within distance `2`
        have := key_a1 ⟨xy.1, a7_unus_mem_armSet_self _, a7_unus_setEDist_adj hadj h⟩
        linarith
      · -- `y` is a root of activity zero: a chord of depth `0`
        have hyX := a7_unus_mem_of_act_zero hd h
        have hed : edgeDepth H X s(xy.1, xy.2) = 0 := by
          show min (depth H X xy.1) (depth H X xy.2) = 0
          rw [a7_unus_depth_of_mem hyX]
          exact Nat.min_zero _
        have h3 : (if edgeDepth H X s(xy.1, xy.2) ≤ 1 then
            ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X s(xy.1, xy.2)) else 0) = 1 := by
          rw [hed]; simp
        have : ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1) ≤ 1 := pow_le_one₀ hdi0 hdi1
        linarith
  · -- the root is not in `Y'`, nor in `Y ∖ Y'`: an exceptional root
    have hrX : treeRoot H X par xy.1 ∈ X := a7_unus_treeRoot_mem hpar _ _ hxr rfl
    have hrnY : treeRoot H X par xy.1 ∉ Y := fun h => hroot (mem_sdiff.2 ⟨h, hrY'⟩)
    have h1 : (if treeRoot H X par xy.1 ∈ X \ Y then ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1)
        else 0) = ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1) := if_pos (mem_sdiff.2 ⟨hrX, hrnY⟩)
    linarith

/-! ### The node -/

/-- **[A7-UNUS] proved from [GEO-DESC]** (the frozen type `A7UnusStmt d`; signature of
`PlanSigs.lean:73`). arms.md:130 "Exceptional roots cost a constant each by counting descendants. A
chord with a deleted endpoint is either within one step of `D`, or incident to an initially deleted
exceptional root." -/
theorem a7_unus {d : ℕ} (hd : 2 ≤ d)
    (H_geo_desc : GeoDescStmt d) :
    A7UnusStmt d := by
  intro a b κ ha hb hκ
  have hE0 : 0 < Real.exp (κ * Real.exp (-(b * Real.log d) * 2)) - 1 := by
    have h1 : 0 < κ * Real.exp (-(b * Real.log d) * 2) := mul_pos hκ (Real.exp_pos _)
    linarith [Real.add_one_lt_exp h1.ne']
  have hEi : 0 ≤ (Real.exp (κ * Real.exp (-(b * Real.log d) * 2)) - 1)⁻¹ := inv_nonneg.2 hE0.le
  refine ⟨(Real.exp (κ * Real.exp (-(b * Real.log d) * 2)) - 1)⁻¹ + 2 + 2 * ((d : ℝ) + 1) ^ 2,
    by positivity, ?_⟩
  intro L A δ hA V _ _ H _ X par hdeg hpar Y' Y hY'Y hYX u hu ω
  classical
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hdi0 : 0 ≤ (d : ℝ)⁻¹ := inv_nonneg.2 hd0.le
  -- the three majorants
  set E := Real.exp (κ * Real.exp (-(b * Real.log d) * 2)) - 1 with hEdef
  have hbr0 : ∀ xy : V × V, 0 ≤ ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1) *
      (Real.exp (A * alphaArm H X par δ (ncEnds H X par L) xy.1 xy.2 +
          κ * ∑ v ∈ armSet H X par xy.1,
            expDistWt H (b * Real.log d) v (crowdSet H X par L)) - 1) := by
    intro xy
    have hSt0 : 0 ≤ ∑ v ∈ armSet H X par xy.1,
        expDistWt H (b * Real.log d) v (crowdSet H X par L) :=
      sum_nonneg fun v _ => expDistWt_nonneg H _ v _
    have hAα : 0 ≤ A * alphaArm H X par δ (ncEnds H X par L) xy.1 xy.2 :=
      mul_nonneg hA (alphaArm_nonneg H X par δ _ _ _)
    refine mul_nonneg (pow_nonneg hdi0 _) ?_
    linarith [Real.add_one_le_exp (A * alphaArm H X par δ (ncEnds H X par L) xy.1 xy.2 +
        κ * ∑ v ∈ armSet H X par xy.1, expDistWt H (b * Real.log d) v (crowdSet H X par L)),
      mul_nonneg hκ.le hSt0]
  have hnn : ∀ xy : V × V, 0 ≤
      (if treeRoot H X par xy.1 ∈ X \ Y then ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1) else 0) +
      E⁻¹ * (((d : ℝ)⁻¹) ^ (2 * depth H X xy.1) *
          (Real.exp (A * alphaArm H X par δ (ncEnds H X par L) xy.1 xy.2 +
              κ * ∑ v ∈ armSet H X par xy.1,
                expDistWt H (b * Real.log d) v (crowdSet H X par L)) - 1)) +
      (if edgeDepth H X s(xy.1, xy.2) ≤ 1 then
        ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X s(xy.1, xy.2)) else 0) := by
    intro xy
    have h1 : 0 ≤ (if treeRoot H X par xy.1 ∈ X \ Y then ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1)
        else 0) := by split_ifs <;> positivity
    have h3 : 0 ≤ (if edgeDepth H X s(xy.1, xy.2) ≤ 1 then
        ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X s(xy.1, xy.2)) else 0) := by split_ifs <;> positivity
    have h2 := mul_nonneg hEi (hbr0 xy)
    linarith
  -- (1) pointwise, then extend the sum to all chord incidences
  have hstep1 : s9Unus H X d par u Y' Y (crowdSet H X par L) ω ≤
      ∑ xy ∈ chordPairs H X par,
        ((if treeRoot H X par xy.1 ∈ X \ Y then ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1) else 0) +
        E⁻¹ * (((d : ℝ)⁻¹) ^ (2 * depth H X xy.1) *
          (Real.exp (A * alphaArm H X par δ (ncEnds H X par L) xy.1 xy.2 +
              κ * ∑ v ∈ armSet H X par xy.1,
                expDistWt H (b * Real.log d) v (crowdSet H X par L)) - 1)) +
        (if edgeDepth H X s(xy.1, xy.2) ≤ 1 then
          ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X s(xy.1, xy.2)) else 0)) := by
    unfold s9Unus
    refine le_trans (sum_le_sum fun xy hxy => ?_)
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun xy _ _ => hnn xy)
    obtain ⟨hc, hnu, hroot⟩ := mem_filter.1 hxy
    exact a7_unus_pt hd ha hb hκ hA hpar hY'Y hYX hu hc hnu hroot
  -- (2) the three sums
  have hS1 : ∑ xy ∈ chordPairs H X par,
      (if treeRoot H X par xy.1 ∈ X \ Y then ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1) else 0) ≤
        2 * ((d : ℝ) + 1) ^ 2 * ((X \ Y).card : ℝ) := by
    rw [← sum_filter]
    have hmaps : ∀ xy ∈ (chordPairs H X par).filter (fun xy => treeRoot H X par xy.1 ∈ X \ Y),
        (fun xy : V × V => treeRoot H X par xy.1) xy ∈ X \ Y := fun xy hxy => (mem_filter.1 hxy).2
    rw [← sum_fiberwise_of_maps_to hmaps]
    calc ∑ i ∈ X \ Y, ∑ xy ∈ ((chordPairs H X par).filter
            (fun xy => treeRoot H X par xy.1 ∈ X \ Y)).filter
            (fun xy => treeRoot H X par xy.1 = i), ((d : ℝ)⁻¹) ^ (2 * depth H X xy.1)
        ≤ ∑ i ∈ X \ Y, 2 * ((d : ℝ) + 1) ^ 2 := by
          refine sum_le_sum fun i hi => le_trans (sum_le_sum_of_subset_of_nonneg ?_ ?_)
            (a7_unus_root_pairs hd H_geo_desc hdeg hpar (mem_sdiff.1 hi).1)
          · intro xy hxy
            simp only [mem_filter] at hxy ⊢
            exact ⟨hxy.1.1, hxy.2⟩
          · intro _ _ _
            exact pow_nonneg hdi0 _
      _ = 2 * ((d : ℝ) + 1) ^ 2 * ((X \ Y).card : ℝ) := by
          rw [sum_const, nsmul_eq_mul]; ring
  have hS2 : ∑ xy ∈ chordPairs H X par,
      E⁻¹ * (((d : ℝ)⁻¹) ^ (2 * depth H X xy.1) *
          (Real.exp (A * alphaArm H X par δ (ncEnds H X par L) xy.1 xy.2 +
              κ * ∑ v ∈ armSet H X par xy.1,
                expDistWt H (b * Real.log d) v (crowdSet H X par L)) - 1)) =
        E⁻¹ * a1Sum H X d par L A b δ κ := by
    rw [← mul_sum]
    rfl
  have hS3 : ∑ xy ∈ chordPairs H X par,
      (if edgeDepth H X s(xy.1, xy.2) ≤ 1 then
        ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X s(xy.1, xy.2)) else 0) ≤ 2 * lowW H X d par 1 := by
    refine le_trans (a7_unus_pairs_le_two H X par
      (fun e => if edgeDepth H X e ≤ 1 then ((d : ℝ)⁻¹) ^ (2 * edgeDepth H X e) else 0)
      (fun e => by split_ifs <;> positivity)) (le_of_eq ?_)
    congr 1
    unfold lowW
    rw [sum_filter]
  -- (3) nonnegativity and the final constant
  have hA1 : 0 ≤ a1Sum H X d par L A b δ κ := sum_nonneg fun xy _ => hbr0 xy
  have hW : 0 ≤ lowW H X d par 1 := sum_nonneg fun e _ => pow_nonneg hdi0 _
  have hN : (0 : ℝ) ≤ ((X \ Y).card : ℝ) := Nat.cast_nonneg _
  rw [sum_add_distrib, sum_add_distrib, hS2] at hstep1
  have hD2 : 0 ≤ 2 * ((d : ℝ) + 1) ^ 2 := by positivity
  nlinarith [mul_nonneg hEi hW, mul_nonneg hEi hN, mul_nonneg hD2 hA1, mul_nonneg hD2 hW,
    mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hA1, mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hN]

/-- Alias of `N.a7_unus` (the name of the task text), the same type. -/
theorem a7_unus_proof {d : ℕ} (hd : 2 ≤ d)
    (H_geo_desc : GeoDescStmt d) :
    A7UnusStmt d :=
  a7_unus hd H_geo_desc

end N
end SCArms
end CritFPTAS
