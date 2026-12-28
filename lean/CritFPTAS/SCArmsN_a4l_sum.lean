import CritFPTAS.SCArmsDefsPlan

/-!
# SC-ARMS sub-node [A4L-SUM] `a4l_sum`: proof (`N.a4l_sum_proof`, the frozen type `A4LSumStmt d`)

arms.md:81–89: "The last step uses Jensen on the ancestor sum and counts at most `d^l` descendants
at offset `l`. To bound the right side, pad the children to `d` with zeros and use
`d^{−2}Σ_{v:v^−=u}L_v^ζ ≥ d^{ζ−1}(L_u−h_u)^ζ ≥ d^{ζ−1}L_u^ζ−Ch_u`. Multiply by `d^{−2r(u)}`, sum,
and use `d^{ζ−1}>1`. The result is bounded by `C Σ_i L_i`."

Frozen statement: `A4LSumStmt` (`SCArmsDefsPlan.lean:297`, sha256
`805de1f548c528563601b50dfcefbfb7fa00340f3f1ee38b9d4ba15f554049f8`); template theorem `a4l_sum`
(`SCArmsSubNodes.lean:54`, sha256 `7465764b6183af37d13515022f0125483609196f3df26e1276347995f8f2c1e8`).
Signature (`scratch/scarms/plan/PlanSigs.lean`):
`theorem a4l_sum {d : ℕ} (hd : 2 ≤ d) (H_geo_desc : GeoDescStmt d) : A4LSumStmt d`.

**Interface hypothesis** (the only one; the `may_assume` of this node): `H_geo_desc : GeoDescStmt d`
(`SCArmsDefsPlan.lean:248`, same frozen file and sha256), "a vertex has at most `(d+1) d^k`
descendants at offset `k`" (arms.md:46, :130). It is used only through its counting bound.

**Proof** (`δ = 1/d`, `r = depth`, `L = lSub`, `h = hWt`, `L̃ = lTil`, `R` the rooted vertices).

1. `0 ≤ h ≤ 1`; `L_u = Σ_{z ⪰ u} δ^{2(r z − r u)} h_z` (`a4l_sum_lSub_eq`).
2. Counting (`a4l_sum_desc_geom`, from `H_geo_desc` fibrewise in the offset):
   `Σ_{z ⪰ u} x^{r z − r u} ≤ (d+1)/(1 − d x)` for `0 ≤ x`, `d x < 1`. Hence `L_u ≤ C₀`.
3. Weighted Jensen (`a4l_sum_wjensen`, from Mathlib's weighted Hölder
   `Real.inner_le_weight_mul_Lp_of_nonneg`) with weights `δ^k`:
   `L̃_v^ζ ≤ 2^{ζ−1} Σ_k δ^k L_{u_k}^ζ`; reindex the ancestors (`a4l_sum_anc_reindex`), swap
   (`Finset.sum_comm'`) and count descendants (step 2 at `x = δ³`):
   `Σ_v δ^{2 r v} L̃_v^ζ ≤ 2^{ζ−1} K₃ Σ_u δ^{2 r u} L_u^ζ`.
4. Reversed parent sum: `L_u ≤ h_u + δ² Σ_{children v} L_v` (`a4l_sum_rec`), at most `d+1` children
   (`a4l_sum_kids_card`, children are neighbours), the power mean
   (`Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg`), the tangent bound
   `x^ζ ≤ y^ζ + ζ x^{ζ−1}(x−y)` (`a4l_sum_tangent`, Bernoulli `one_add_mul_self_le_rpow_one_add`)
   and `L_u ≤ C₀` give `δ^{2 r u} L_u^ζ ≤ ρ Σ_{children} δ^{2 r v} L_v^ζ + K δ^{2 r u} h_u` with
   `ρ = ((d+1)δ²)^{ζ−1} < 1` (here `d ≥ 2` gives `d+1 < d²`; the source pads to `d` children and uses
   `d^{ζ−1} > 1`; the root vertices, with up to `d+1` children, are covered by the same bound).
   Summing (each non-root has one parent, `a4l_sum_kids_sum`) and
   `Σ_{u∈R} δ^{2 r u} h_u = Σ_{i∈X} L_i` (`a4l_sum_roots`): `(1−ρ) Σ_u δ^{2 r u} L_u^ζ ≤ K Σ_i L_i`.

Constants are fixed definitions of `d, ζ` (`a4l_sum_C`), chosen before the graph. All sums are finite.
Helpers are prefixed `a4l_sum_`. The depth/arm facts are adapted (restated on `iterate` and
re-proved) from the pattern of `SCForest.N.core_of_f10_aux` (`SCForestCoreBase.lean`, an upstream
proof module that is not imported here, §4c); no other module is imported.
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

noncomputable section

namespace CritFPTAS
namespace SCArms
namespace N

open Finset SimpleGraph SCForest
open Classical

/-! ## Elementary real inequalities -/

section a4l_sum_real

/-- Finite geometric sums over an arbitrary finite set of exponents. -/
lemma a4l_sum_geom_le (T : Finset ℕ) {y : ℝ} (h0 : 0 ≤ y) (h1 : y < 1) :
    ∑ k ∈ T, y ^ k ≤ (1 - y)⁻¹ := by
  rw [← tsum_geometric_of_lt_one h0 h1]
  exact (summable_geometric_of_lt_one h0 h1).sum_le_tsum T (fun k _ => pow_nonneg h0 k)

/-- Weighted Jensen for `x ↦ x^p`, unnormalised weights: `(Σ w f)^p ≤ (Σ w)^{p−1} Σ w f^p`. -/
lemma a4l_sum_wjensen {ι : Type*} (s : Finset ι) (w f : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hf : ∀ i, 0 ≤ f i) {p : ℝ} (hp : 1 ≤ p) :
    (∑ i ∈ s, w i * f i) ^ p ≤ (∑ i ∈ s, w i) ^ (p - 1) * ∑ i ∈ s, w i * f i ^ p := by
  have h := Real.inner_le_weight_mul_Lp_of_nonneg s hp w f hw hf
  have hW : 0 ≤ ∑ i ∈ s, w i := sum_nonneg fun i _ => hw i
  have hS : 0 ≤ ∑ i ∈ s, w i * f i ^ p :=
    sum_nonneg fun i _ => mul_nonneg (hw i) (Real.rpow_nonneg (hf i) _)
  have hL : 0 ≤ ∑ i ∈ s, w i * f i := sum_nonneg fun i _ => mul_nonneg (hw i) (hf i)
  have hp0 : 0 ≤ p := by linarith
  have hp' : p ≠ 0 := by intro h; rw [h] at hp; linarith
  calc (∑ i ∈ s, w i * f i) ^ p
      ≤ ((∑ i ∈ s, w i) ^ (1 - p⁻¹) * (∑ i ∈ s, w i * f i ^ p) ^ p⁻¹) ^ p :=
        Real.rpow_le_rpow hL h hp0
    _ = (∑ i ∈ s, w i) ^ (p - 1) * ∑ i ∈ s, w i * f i ^ p := by
        rw [Real.mul_rpow (Real.rpow_nonneg hW _) (Real.rpow_nonneg hS _), ← Real.rpow_mul hW,
          Real.rpow_inv_rpow hS hp', sub_mul, inv_mul_cancel₀ hp', one_mul]

/-- Tangent-line bound for the convex `x ↦ x^p`: `x^p ≤ y^p + p x^{p−1}(x − y)` for `0 ≤ y ≤ x`. -/
lemma a4l_sum_tangent {x y p : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (hp : 1 ≤ p) :
    x ^ p ≤ y ^ p + p * x ^ (p - 1) * (x - y) := by
  rcases eq_or_lt_of_le (hy.trans hyx) with hx0 | hx0
  · have hy0 : y = 0 := le_antisymm (hx0 ▸ hyx) hy
    subst hy0
    rw [← hx0]
    simp
  · have hs : -1 ≤ y / x - 1 := by have := div_nonneg hy hx0.le; linarith
    have hb := one_add_mul_self_le_rpow_one_add hs hp
    rw [add_sub_cancel, Real.div_rpow hy hx0.le] at hb
    have hxp : 0 < x ^ p := Real.rpow_pos_of_pos hx0 p
    rw [le_div_iff₀ hxp] at hb
    have hx1 : x ^ p = x ^ (p - 1) * x := by
      rw [← Real.rpow_add_one hx0.ne', sub_add_cancel]
    have hxne : x ≠ 0 := hx0.ne'
    have key : (1 + p * (y / x - 1)) * x ^ p = x ^ p - p * x ^ (p - 1) * (x - y) := by
      rw [hx1]
      field_simp
      ring
    rw [key] at hb
    linarith

end a4l_sum_real

/-! ## Breadth-first forest facts -/

section a4l_sum_forest

variable {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} {X : Finset V}
  {par : V → Option V}

/-- The forest parent step `y ↦ (par y).getD y` (the map iterated by `armAt`). -/
abbrev a4l_sum_f (par : V → Option V) : V → V := fun y => (par y).getD y

lemma a4l_sum_depth_of_mem {x : V} (hx : x ∈ X) : depth H X x = 0 :=
  Nat.le_zero.1 (Nat.sInf_le ⟨x, hx, Walk.nil, rfl⟩)

lemma a4l_sum_rooted_of_adj {x y : V} (h : H.Adj x y) (hy : Rooted H X y) : Rooted H X x := by
  obtain ⟨i, hi, hr⟩ := hy
  exact ⟨i, hi, h.reachable.trans hr⟩

lemma a4l_sum_mem_of_depth_zero {x : V} (hx : Rooted H X x) (h0 : depth H X x = 0) : x ∈ X := by
  obtain ⟨i₀, hi₀, hr⟩ := hx
  have hne : {r : ℕ | ∃ i ∈ X, ∃ p : H.Walk x i, p.length = r}.Nonempty :=
    ⟨_, i₀, hi₀, hr.some, rfl⟩
  obtain ⟨i, hi, p, hp⟩ := Nat.sInf_mem hne
  have hp' : p.length = 0 := by rw [hp]; exact h0
  have hxi : x = i := Walk.eq_of_length_eq_zero hp'
  subst hxi
  exact hi

/-- The arm `f^[k] x` of a rooted vertex stays rooted and climbs one level per step. -/
lemma a4l_sum_iter (hpar : IsBFSForest H X par) {x : V} (hx : Rooted H X x) :
    ∀ k, k ≤ depth H X x →
      Rooted H X ((a4l_sum_f par)^[k] x) ∧ depth H X ((a4l_sum_f par)^[k] x) + k = depth H X x
  | 0, _ => by simp [hx]
  | k + 1, hk => by
    obtain ⟨hr, hd⟩ := a4l_sum_iter hpar hx k (by omega)
    have hnot : (a4l_sum_f par)^[k] x ∉ X := fun h => by
      rw [a4l_sum_depth_of_mem h] at hd; omega
    obtain ⟨y, hy, hadj, hdy⟩ := (hpar _).1 ⟨hr, hnot⟩
    have hstep : (a4l_sum_f par)^[k + 1] x = y := by
      rw [Function.iterate_succ_apply']
      show (par _).getD _ = y
      rw [hy]; rfl
    rw [hstep]
    exact ⟨a4l_sum_rooted_of_adj hadj.symm hr, by omega⟩

lemma a4l_sum_arm_eq {x : V} {k : ℕ} (hk : k ≤ depth H X x) :
    armAt H X par x k = (a4l_sum_f par)^[k] x := by
  simp only [armAt, Nat.min_eq_left hk]

lemma a4l_sum_arm_zero (x : V) : armAt H X par x 0 = x := by
  simp [armAt]

lemma a4l_sum_arm_rooted (hpar : IsBFSForest H X par) {x : V} (hx : Rooted H X x) (k : ℕ) :
    Rooted H X (armAt H X par x k) := by
  have := (a4l_sum_iter hpar hx (min k (depth H X x)) (Nat.min_le_right _ _)).1
  exact this

lemma a4l_sum_arm_depth (hpar : IsBFSForest H X par) {x : V} (hx : Rooted H X x) {k : ℕ}
    (hk : k ≤ depth H X x) : depth H X (armAt H X par x k) = depth H X x - k := by
  rw [a4l_sum_arm_eq hk]
  have := (a4l_sum_iter hpar hx k hk).2
  omega

lemma a4l_sum_arm_arm (hpar : IsBFSForest H X par) {x : V} (hx : Rooted H X x) {j m : ℕ}
    (hjm : j + m ≤ depth H X x) :
    armAt H X par (armAt H X par x j) m = armAt H X par x (j + m) := by
  have hj : j ≤ depth H X x := by omega
  have hm : m ≤ depth H X (armAt H X par x j) := by
    rw [a4l_sum_arm_depth hpar hx hj]; omega
  rw [a4l_sum_arm_eq hm, a4l_sum_arm_eq hj, a4l_sum_arm_eq hjm, ← Function.iterate_add_apply,
    Nat.add_comm m j]

open Classical in
/-- The descendants `z ⪰ u` (the summation set of `lSub`). -/
def a4l_sum_desc (H : SimpleGraph V) (X : Finset V) (par : V → Option V) (u : V) : Finset V :=
  univ.filter (fun z => Rooted H X z ∧ depth H X u ≤ depth H X z ∧
      armAt H X par z (depth H X z - depth H X u) = u)

open Classical in
/-- The children of `u`: rooted vertices one level deeper whose parent is `u`. -/
def a4l_sum_kids (H : SimpleGraph V) (X : Finset V) (par : V → Option V) (u : V) : Finset V :=
  univ.filter (fun v => Rooted H X v ∧ depth H X v = depth H X u + 1 ∧ armAt H X par v 1 = u)

open Classical in
/-- The ancestors `u ⪯ v`. -/
def a4l_sum_anc (H : SimpleGraph V) (X : Finset V) (par : V → Option V) (v : V) : Finset V :=
  univ.filter (fun u => Rooted H X u ∧ depth H X u ≤ depth H X v ∧
      armAt H X par v (depth H X v - depth H X u) = u)

lemma a4l_sum_mem_desc {u z : V} : z ∈ a4l_sum_desc H X par u ↔
    Rooted H X z ∧ depth H X u ≤ depth H X z ∧
      armAt H X par z (depth H X z - depth H X u) = u := by
  classical
  unfold a4l_sum_desc
  simp only [mem_filter, mem_univ, true_and]

lemma a4l_sum_mem_kids {u v : V} : v ∈ a4l_sum_kids H X par u ↔
    Rooted H X v ∧ depth H X v = depth H X u + 1 ∧ armAt H X par v 1 = u := by
  classical
  unfold a4l_sum_kids
  simp only [mem_filter, mem_univ, true_and]

lemma a4l_sum_mem_anc {u v : V} : u ∈ a4l_sum_anc H X par v ↔
    Rooted H X u ∧ depth H X u ≤ depth H X v ∧
      armAt H X par v (depth H X v - depth H X u) = u := by
  classical
  unfold a4l_sum_anc
  simp only [mem_filter, mem_univ, true_and]

lemma a4l_sum_mem_R {v : V} : v ∈ (univ.filter (Rooted H X) : Finset V) ↔ Rooted H X v := by
  simp only [mem_filter, mem_univ, true_and]

/-- A descendant `z ≠ u` of `u` lies below the child `armAt z (r z − r u − 1)` of `u`. -/
lemma a4l_sum_desc_step (hpar : IsBFSForest H X par) {u z : V}
    (hz : z ∈ a4l_sum_desc H X par u) (hzu : z ≠ u) :
    armAt H X par z (depth H X z - depth H X u - 1) ∈ a4l_sum_kids H X par u ∧
      z ∈ a4l_sum_desc H X par (armAt H X par z (depth H X z - depth H X u - 1)) ∧
      depth H X z - depth H X u =
        depth H X z - depth H X (armAt H X par z (depth H X z - depth H X u - 1)) + 1 := by
  obtain ⟨hr, hle, harm⟩ := a4l_sum_mem_desc.1 hz
  have hlt : depth H X u < depth H X z := by
    rcases eq_or_lt_of_le hle with h | h
    · exfalso
      have h0 : depth H X z - depth H X u = 0 := by omega
      rw [h0, a4l_sum_arm_zero] at harm
      exact hzu harm
    · exact h
  have hk1 : depth H X z - depth H X u - 1 ≤ depth H X z := by omega
  have hdv : depth H X (armAt H X par z (depth H X z - depth H X u - 1)) = depth H X u + 1 := by
    rw [a4l_sum_arm_depth hpar hr hk1]; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [a4l_sum_mem_kids]
    refine ⟨a4l_sum_arm_rooted hpar hr _, hdv, ?_⟩
    rw [a4l_sum_arm_arm hpar hr (by omega), Nat.sub_add_cancel (by omega)]
    exact harm
  · rw [a4l_sum_mem_desc]
    refine ⟨hr, by omega, ?_⟩
    have e : depth H X z - depth H X (armAt H X par z (depth H X z - depth H X u - 1)) =
        depth H X z - depth H X u - 1 := by rw [hdv]; omega
    rw [e]
  · rw [hdv]; omega

/-- The children sets are disjoint and consist of rooted vertices. -/
lemma a4l_sum_kids_sum (g : V → ℝ) (hg : ∀ v, 0 ≤ g v) :
    ∑ u ∈ (univ.filter (Rooted H X) : Finset V), ∑ v ∈ a4l_sum_kids H X par u, g v ≤
      ∑ v ∈ (univ.filter (Rooted H X) : Finset V), g v := by
  rw [← sum_biUnion]
  · apply sum_le_sum_of_subset_of_nonneg
    · intro v hv
      rw [mem_biUnion] at hv
      obtain ⟨u, -, hv⟩ := hv
      rw [a4l_sum_mem_kids] at hv
      exact a4l_sum_mem_R.2 hv.1
    · intro v _ _
      exact hg v
  · intro u₁ _ u₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro v h1 h2
    rw [a4l_sum_mem_kids] at h1 h2
    exact hne (h1.2.2.symm.trans h2.2.2)

/-- In a forest of maximum degree `d + 1` a vertex has at most `d + 1` children (they are
neighbours). -/
lemma a4l_sum_kids_card [DecidableRel H.Adj] {d : ℕ} (hdeg : ∀ v, H.degree v ≤ d + 1)
    (hpar : IsBFSForest H X par) (u : V) :
    ((a4l_sum_kids H X par u).card : ℝ) ≤ (d : ℝ) + 1 := by
  have hsub : a4l_sum_kids H X par u ⊆ H.neighborFinset u := by
    intro v hv
    obtain ⟨hr, hdv, harm⟩ := a4l_sum_mem_kids.1 hv
    have hnot : v ∉ X := fun h => by rw [a4l_sum_depth_of_mem h] at hdv; omega
    obtain ⟨y, hy, hadj, -⟩ := (hpar v).1 ⟨hr, hnot⟩
    have h1 : armAt H X par v 1 = y := by
      rw [a4l_sum_arm_eq (by omega : 1 ≤ depth H X v)]
      simp [a4l_sum_f, hy]
    rw [mem_neighborFinset, ← harm, h1]
    exact hadj.symm
  have := card_le_card hsub
  rw [card_neighborFinset_eq_degree] at this
  exact_mod_cast this.trans (hdeg u)

end a4l_sum_forest

/-! ## The weights `h`, `L`, `L̃` -/

section a4l_sum_weights

variable {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} {X : Finset V}
  {par : V → Option V}

lemma a4l_sum_exp_le_one {d : ℕ} (hd : 1 ≤ d) (n : ℕ) : Real.exp (-Real.log d * n) ≤ 1 := by
  rw [Real.exp_le_one_iff]
  have h1 : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd)
  have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  nlinarith

lemma a4l_sum_hWt_nonneg (d : ℕ) (D : Finset V) (z : V) : 0 ≤ hWt H X d par D z := by
  unfold hWt expDistWt
  split_ifs <;> positivity

lemma a4l_sum_hWt_le_one {d : ℕ} (hd : 1 ≤ d) (D : Finset V) (z : V) :
    hWt H X d par D z ≤ 1 := by
  unfold hWt expDistWt
  split_ifs <;> first | exact a4l_sum_exp_le_one hd _ | norm_num

lemma a4l_sum_lSub_eq (d : ℕ) (D : Finset V) (u : V) :
    lSub H X d par D u = ∑ z ∈ a4l_sum_desc H X par u,
      ((d : ℝ)⁻¹) ^ (2 * (depth H X z - depth H X u)) * hWt H X d par D z := rfl

lemma a4l_sum_lSub_nonneg (d : ℕ) (D : Finset V) (u : V) : 0 ≤ lSub H X d par D u := by
  rw [a4l_sum_lSub_eq]
  exact sum_nonneg fun z _ =>
    mul_nonneg (pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg d)) _) (a4l_sum_hWt_nonneg d D z)

/-- `h_u ≤ L_u` for a rooted `u` (the term `z = u`). -/
lemma a4l_sum_hWt_le_lSub (d : ℕ) (D : Finset V) {u : V} (hu : Rooted H X u) :
    hWt H X d par D u ≤ lSub H X d par D u := by
  rw [a4l_sum_lSub_eq]
  have hmem : u ∈ a4l_sum_desc H X par u := by
    rw [a4l_sum_mem_desc]
    exact ⟨hu, le_rfl, by rw [Nat.sub_self, a4l_sum_arm_zero]⟩
  have := single_le_sum (f := fun z => ((d : ℝ)⁻¹) ^ (2 * (depth H X z - depth H X u)) *
      hWt H X d par D z)
    (fun z _ => mul_nonneg (pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg d)) _)
      (a4l_sum_hWt_nonneg d D z)) hmem
  simpa using this

/-- **Descendant counting** (from `H_geo_desc`, fibrewise in the offset `r z − r u`). -/
lemma a4l_sum_desc_geom [DecidableRel H.Adj] {d : ℕ} (hdeg : ∀ v, H.degree v ≤ d + 1)
    (hpar : IsBFSForest H X par) (H_geo_desc : GeoDescStmt d) (u : V) {x : ℝ} (hx : 0 ≤ x)
    (hdx : (d : ℝ) * x < 1) :
    ∑ z ∈ a4l_sum_desc H X par u, x ^ (depth H X z - depth H X u) ≤
      ((d : ℝ) + 1) * (1 - (d : ℝ) * x)⁻¹ := by
  rw [← sum_fiberwise_of_maps_to' (t := (a4l_sum_desc H X par u).image
      (fun z => depth H X z - depth H X u)) (fun z hz => mem_image_of_mem _ hz)]
  calc ∑ k ∈ (a4l_sum_desc H X par u).image (fun z => depth H X z - depth H X u),
        ∑ z ∈ a4l_sum_desc H X par u with depth H X z - depth H X u = k, x ^ k
      = ∑ k ∈ (a4l_sum_desc H X par u).image (fun z => depth H X z - depth H X u),
          (((a4l_sum_desc H X par u).filter
            (fun z => depth H X z - depth H X u = k)).card : ℝ) * x ^ k := by
        refine sum_congr rfl fun k _ => ?_
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ (a4l_sum_desc H X par u).image (fun z => depth H X z - depth H X u),
          ((d : ℝ) + 1) * ((d : ℝ) * x) ^ k := by
        refine sum_le_sum fun k _ => ?_
        have hcard : (((a4l_sum_desc H X par u).filter
            (fun z => depth H X z - depth H X u = k)).card : ℝ) ≤ ((d : ℝ) + 1) * (d : ℝ) ^ k := by
          refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (H_geo_desc V H X par hdeg hpar u k)
          intro z hz
          rw [mem_filter, a4l_sum_mem_desc] at hz
          obtain ⟨⟨hr, hle, harm⟩, hk⟩ := hz
          simp only [mem_filter, mem_univ, true_and]
          refine ⟨hr, by omega, ?_⟩
          rw [← hk]
          exact harm
        rw [mul_pow, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hcard (pow_nonneg hx _)
    _ = ((d : ℝ) + 1) * ∑ k ∈ (a4l_sum_desc H X par u).image (fun z => depth H X z - depth H X u),
          ((d : ℝ) * x) ^ k := by rw [mul_sum]
    _ ≤ ((d : ℝ) + 1) * (1 - (d : ℝ) * x)⁻¹ := by
        gcongr
        exact a4l_sum_geom_le _ (mul_nonneg (Nat.cast_nonneg d) hx) hdx

end a4l_sum_weights

/-! ## Constants (fixed definitions of `d` and `ζ`) -/

/-- `C₀ = (d+1)/(1 − d·d^{−2})`: the uniform bound `L_u ≤ C₀`. -/
def a4l_sum_C0 (d : ℕ) : ℝ := ((d : ℝ) + 1) * (1 - (d : ℝ) * ((d : ℝ)⁻¹) ^ 2)⁻¹

/-- `K₃ = (d+1)/(1 − d·d^{−3})`: the descendant count at weight `d^{−3}` per level. -/
def a4l_sum_K3 (d : ℕ) : ℝ := ((d : ℝ) + 1) * (1 - (d : ℝ) * ((d : ℝ)⁻¹) ^ 3)⁻¹

/-- `ρ = ((d+1) d^{−2})^{ζ−1} < 1`: the contraction of the reversed parent sum. -/
def a4l_sum_rho (d : ℕ) (ζ : ℝ) : ℝ := (((d : ℝ) + 1) * ((d : ℝ)⁻¹) ^ 2) ^ (ζ - 1)

/-- `C_B = ζ C₀^{ζ−1}/(1 − ρ)`: `Σ_u d^{−2r(u)} L_u^ζ ≤ C_B Σ_{i∈X} L_i`. -/
def a4l_sum_CB (d : ℕ) (ζ : ℝ) : ℝ := ζ * a4l_sum_C0 d ^ (ζ - 1) / (1 - a4l_sum_rho d ζ)

/-- The constant of `A4LSumStmt`: `C = 2^{ζ−1} K₃ C_B`. -/
def a4l_sum_C (d : ℕ) (ζ : ℝ) : ℝ := 2 ^ (ζ - 1) * a4l_sum_K3 d * a4l_sum_CB d ζ

section a4l_sum_consts

variable {d : ℕ}

lemma a4l_sum_delta_facts (hd : 2 ≤ d) :
    0 ≤ (d : ℝ)⁻¹ ∧ (d : ℝ)⁻¹ ≤ 1 / 2 ∧ (d : ℝ) * ((d : ℝ)⁻¹) ^ 2 < 1 ∧
      (d : ℝ) * ((d : ℝ)⁻¹) ^ 3 < 1 ∧ ((d : ℝ) + 1) * ((d : ℝ)⁻¹) ^ 2 < 1 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hdne : (d : ℝ) ≠ 0 := hdpos.ne'
  have hδ0 : 0 ≤ (d : ℝ)⁻¹ := inv_nonneg.2 hdpos.le
  have hδh : (d : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ hdpos (by norm_num)]; norm_num; linarith
  have hδ1 : (d : ℝ)⁻¹ < 1 := by linarith
  have e2 : (d : ℝ) * ((d : ℝ)⁻¹) ^ 2 = (d : ℝ)⁻¹ := by
    rw [pow_two, ← mul_assoc, mul_inv_cancel₀ hdne, one_mul]
  have e3 : (d : ℝ) * ((d : ℝ)⁻¹) ^ 3 = ((d : ℝ)⁻¹) ^ 2 := by
    rw [pow_succ, mul_comm (((d : ℝ)⁻¹) ^ 2), ← mul_assoc, mul_inv_cancel₀ hdne, one_mul]
  refine ⟨hδ0, hδh, by rw [e2]; exact hδ1, ?_, ?_⟩
  · rw [e3]; exact pow_lt_one₀ hδ0 hδ1 (by norm_num)
  · rw [inv_pow, ← div_eq_mul_inv, div_lt_one (by positivity)]
    nlinarith

lemma a4l_sum_C0_nonneg (hd : 2 ≤ d) : 0 ≤ a4l_sum_C0 d := by
  obtain ⟨-, -, h2, -, -⟩ := a4l_sum_delta_facts hd
  unfold a4l_sum_C0
  have : 0 < 1 - (d : ℝ) * ((d : ℝ)⁻¹) ^ 2 := by linarith
  positivity

lemma a4l_sum_K3_nonneg (hd : 2 ≤ d) : 0 ≤ a4l_sum_K3 d := by
  obtain ⟨-, -, -, h3, -⟩ := a4l_sum_delta_facts hd
  unfold a4l_sum_K3
  have : 0 < 1 - (d : ℝ) * ((d : ℝ)⁻¹) ^ 3 := by linarith
  positivity

lemma a4l_sum_rho_lt_one (hd : 2 ≤ d) {ζ : ℝ} (hζ : 1 < ζ) : a4l_sum_rho d ζ < 1 := by
  obtain ⟨-, -, -, -, h⟩ := a4l_sum_delta_facts hd
  unfold a4l_sum_rho
  exact Real.rpow_lt_one (by positivity) h (by linarith)

lemma a4l_sum_CB_nonneg (hd : 2 ≤ d) {ζ : ℝ} (hζ : 1 < ζ) : 0 ≤ a4l_sum_CB d ζ := by
  unfold a4l_sum_CB
  have h1 := a4l_sum_rho_lt_one hd hζ
  have h0 := Real.rpow_nonneg (a4l_sum_C0_nonneg hd) (ζ - 1)
  have : 0 < 1 - a4l_sum_rho d ζ := by linarith
  have : 0 ≤ ζ := by linarith
  positivity

lemma a4l_sum_C_nonneg (hd : 2 ≤ d) {ζ : ℝ} (hζ : 1 < ζ) : 0 ≤ a4l_sum_C d ζ := by
  unfold a4l_sum_C
  have := a4l_sum_K3_nonneg hd
  have := a4l_sum_CB_nonneg hd hζ
  positivity

end a4l_sum_consts

/-! ## The reversed parent sum (`Σ_u d^{−2r(u)} L_u^ζ ≤ C_B Σ_i L_i`) -/

section a4l_sum_parent

variable {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} {X : Finset V}
  {par : V → Option V}

/-- `L_u ≤ C₀`. -/
lemma a4l_sum_lSub_le [DecidableRel H.Adj] {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ v, H.degree v ≤ d + 1) (hpar : IsBFSForest H X par) (H_geo_desc : GeoDescStmt d)
    (D : Finset V) (u : V) : lSub H X d par D u ≤ a4l_sum_C0 d := by
  obtain ⟨hδ0, -, h2, -, -⟩ := a4l_sum_delta_facts hd
  rw [a4l_sum_lSub_eq]
  calc ∑ z ∈ a4l_sum_desc H X par u,
        ((d : ℝ)⁻¹) ^ (2 * (depth H X z - depth H X u)) * hWt H X d par D z
      ≤ ∑ z ∈ a4l_sum_desc H X par u, (((d : ℝ)⁻¹) ^ 2) ^ (depth H X z - depth H X u) := by
        refine sum_le_sum fun z _ => ?_
        rw [← pow_mul]
        exact mul_le_of_le_one_right (pow_nonneg hδ0 _) (a4l_sum_hWt_le_one (by omega) D z)
    _ ≤ a4l_sum_C0 d :=
        a4l_sum_desc_geom hdeg hpar H_geo_desc u (pow_nonneg hδ0 2) h2

/-- **The recursion** `L_u ≤ h_u + d^{−2} Σ_{children v} L_v` (for every `u`; an unrooted `u` has
no descendants). -/
lemma a4l_sum_rec (hpar : IsBFSForest H X par) (d : ℕ) (D : Finset V) (u : V) :
    lSub H X d par D u ≤ hWt H X d par D u +
      ((d : ℝ)⁻¹) ^ 2 * ∑ v ∈ a4l_sum_kids H X par u, lSub H X d par D v := by
  have hδ0 : 0 ≤ (d : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg d)
  rw [a4l_sum_lSub_eq, ← sum_filter_add_sum_filter_not (a4l_sum_desc H X par u) (fun z => z = u)]
  refine add_le_add ?_ ?_
  · calc ∑ z ∈ (a4l_sum_desc H X par u).filter (fun z => z = u),
          ((d : ℝ)⁻¹) ^ (2 * (depth H X z - depth H X u)) * hWt H X d par D z
        ≤ ∑ z ∈ ({u} : Finset V),
          ((d : ℝ)⁻¹) ^ (2 * (depth H X z - depth H X u)) * hWt H X d par D z := by
          refine sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro z hz
            rw [mem_filter] at hz
            exact mem_singleton.2 hz.2
          · intro z _ _
            exact mul_nonneg (pow_nonneg hδ0 _) (a4l_sum_hWt_nonneg d D z)
      _ = hWt H X d par D u := by simp
  · rw [← sum_fiberwise_of_maps_to (t := a4l_sum_kids H X par u)
      (g := fun z => armAt H X par z (depth H X z - depth H X u - 1)) ?_, mul_sum]
    · refine sum_le_sum fun v hv => ?_
      rw [a4l_sum_lSub_eq, mul_sum]
      calc ∑ z ∈ ((a4l_sum_desc H X par u).filter (fun z => ¬ z = u)).filter
            (fun z => armAt H X par z (depth H X z - depth H X u - 1) = v),
            ((d : ℝ)⁻¹) ^ (2 * (depth H X z - depth H X u)) * hWt H X d par D z
          = ∑ z ∈ ((a4l_sum_desc H X par u).filter (fun z => ¬ z = u)).filter
            (fun z => armAt H X par z (depth H X z - depth H X u - 1) = v),
            ((d : ℝ)⁻¹) ^ 2 * (((d : ℝ)⁻¹) ^ (2 * (depth H X z - depth H X v)) *
              hWt H X d par D z) := by
            refine sum_congr rfl fun z hz => ?_
            rw [mem_filter, mem_filter] at hz
            obtain ⟨⟨hz1, hz2⟩, hz3⟩ := hz
            have e := (a4l_sum_desc_step hpar hz1 hz2).2.2
            rw [hz3] at e
            rw [e, ← mul_assoc, ← pow_add]
            ring_nf
        _ ≤ ∑ z ∈ a4l_sum_desc H X par v,
            ((d : ℝ)⁻¹) ^ 2 * (((d : ℝ)⁻¹) ^ (2 * (depth H X z - depth H X v)) *
              hWt H X d par D z) := by
            refine sum_le_sum_of_subset_of_nonneg ?_ ?_
            · intro z hz
              rw [mem_filter, mem_filter] at hz
              obtain ⟨⟨hz1, hz2⟩, hz3⟩ := hz
              have h := (a4l_sum_desc_step hpar hz1 hz2).2.1
              rw [hz3] at h
              exact h
            · intro z _ _
              exact mul_nonneg (pow_nonneg hδ0 _)
                (mul_nonneg (pow_nonneg hδ0 _) (a4l_sum_hWt_nonneg d D z))
    · intro z hz
      rw [mem_filter] at hz
      exact (a4l_sum_desc_step hpar hz.1 hz.2).1

/-- `Σ_{u∈R} d^{−2r(u)} h_u = Σ_{i∈X} L_i` (each rooted `z` has the root ancestor
`armAt z (r z)`). -/
lemma a4l_sum_roots (hpar : IsBFSForest H X par) (d : ℕ) (D : Finset V) :
    ∑ z ∈ (univ.filter (Rooted H X) : Finset V),
        ((d : ℝ)⁻¹) ^ (2 * depth H X z) * hWt H X d par D z =
      ∑ i ∈ X, lSub H X d par D i := by
  rw [← sum_fiberwise_of_maps_to (s := (univ.filter (Rooted H X) : Finset V)) (t := X)
    (g := fun z => armAt H X par z (depth H X z)) ?_]
  · refine sum_congr rfl fun i hi => ?_
    rw [a4l_sum_lSub_eq]
    refine sum_congr ?_ fun z _ => by rw [a4l_sum_depth_of_mem hi, Nat.sub_zero]
    ext z
    rw [mem_filter, a4l_sum_mem_R, a4l_sum_mem_desc, a4l_sum_depth_of_mem hi, Nat.sub_zero]
    exact ⟨fun h => ⟨h.1, Nat.zero_le _, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  · intro z hz
    rw [a4l_sum_mem_R] at hz
    apply a4l_sum_mem_of_depth_zero (a4l_sum_arm_rooted hpar hz _)
    rw [a4l_sum_arm_depth hpar hz le_rfl, Nat.sub_self]

/-- **The per-vertex inequality** `d^{−2r(u)} L_u^ζ ≤ ρ Σ_{children} d^{−2r(v)} L_v^ζ +
ζ C₀^{ζ−1} d^{−2r(u)} h_u`. -/
lemma a4l_sum_local [DecidableRel H.Adj] {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ v, H.degree v ≤ d + 1) (hpar : IsBFSForest H X par) (H_geo_desc : GeoDescStmt d)
    {ζ : ℝ} (hζ : 1 < ζ) (D : Finset V) {u : V} (hu : Rooted H X u) :
    ((d : ℝ)⁻¹) ^ (2 * depth H X u) * lSub H X d par D u ^ ζ ≤
      a4l_sum_rho d ζ * ∑ v ∈ a4l_sum_kids H X par u,
          ((d : ℝ)⁻¹) ^ (2 * depth H X v) * lSub H X d par D v ^ ζ +
        ζ * a4l_sum_C0 d ^ (ζ - 1) * (((d : ℝ)⁻¹) ^ (2 * depth H X u) * hWt H X d par D u) := by
  obtain ⟨hδ0, -, -, -, -⟩ := a4l_sum_delta_facts hd
  have hdpos : (0 : ℝ) < d := by have : (2 : ℝ) ≤ d := by exact_mod_cast hd
                                 linarith
  have hδpos : 0 < (d : ℝ)⁻¹ := inv_pos.2 hdpos
  set L := lSub H X d par D u with hLdef
  set h := hWt H X d par D u with hhdef
  set A := ∑ v ∈ a4l_sum_kids H X par u, lSub H X d par D v with hAdef
  set B := ∑ v ∈ a4l_sum_kids H X par u, lSub H X d par D v ^ ζ with hBdef
  have hh0 : 0 ≤ h := a4l_sum_hWt_nonneg d D u
  have hhL : h ≤ L := a4l_sum_hWt_le_lSub d D hu
  have hLC : L ≤ a4l_sum_C0 d := a4l_sum_lSub_le hd hdeg hpar H_geo_desc D u
  have hrec : L ≤ h + ((d : ℝ)⁻¹) ^ 2 * A := a4l_sum_rec hpar d D u
  have hA0 : 0 ≤ A := sum_nonneg fun v _ => a4l_sum_lSub_nonneg d D v
  have hB0 : 0 ≤ B := sum_nonneg fun v _ => Real.rpow_nonneg (a4l_sum_lSub_nonneg d D v) _
  have hζ0 : 0 ≤ ζ := by linarith
  have hζ1 : 0 ≤ ζ - 1 := by linarith
  -- tangent bound
  have t1 : L ^ ζ ≤ (L - h) ^ ζ + ζ * L ^ (ζ - 1) * h := by
    have := a4l_sum_tangent (x := L) (y := L - h) (by linarith) (by linarith) hζ.le
    rwa [sub_sub_cancel] at this
  -- the children
  have t2 : (L - h) ^ ζ ≤ (((d : ℝ)⁻¹) ^ 2 * A) ^ ζ :=
    Real.rpow_le_rpow (by linarith) (by linarith) hζ0
  have t3 : A ^ ζ ≤ ((d : ℝ) + 1) ^ (ζ - 1) * B := by
    have hpm := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := a4l_sum_kids H X par u)
      (f := fun v => lSub H X d par D v) hζ.le (fun v _ => a4l_sum_lSub_nonneg d D v)
    refine hpm.trans (mul_le_mul_of_nonneg_right ?_ hB0)
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (a4l_sum_kids_card hdeg hpar u) hζ1
  have t5 : (((d : ℝ)⁻¹) ^ 2) ^ ζ * ((d : ℝ) + 1) ^ (ζ - 1) =
      ((d : ℝ)⁻¹) ^ 2 * a4l_sum_rho d ζ := by
    have hpos : 0 < ((d : ℝ)⁻¹) ^ 2 := pow_pos hδpos 2
    unfold a4l_sum_rho
    rw [Real.mul_rpow (by positivity) (pow_nonneg hδ0 2)]
    have : (((d : ℝ)⁻¹) ^ 2) ^ ζ = (((d : ℝ)⁻¹) ^ 2) ^ (ζ - 1) * ((d : ℝ)⁻¹) ^ 2 := by
      rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
    rw [this]
    ring
  have t6 : ζ * L ^ (ζ - 1) * h ≤ ζ * a4l_sum_C0 d ^ (ζ - 1) * h := by
    have : L ^ (ζ - 1) ≤ a4l_sum_C0 d ^ (ζ - 1) :=
      Real.rpow_le_rpow (by linarith) hLC hζ1
    have := mul_le_mul_of_nonneg_left this hζ0
    exact mul_le_mul_of_nonneg_right this hh0
  have hmain : L ^ ζ ≤ ((d : ℝ)⁻¹) ^ 2 * a4l_sum_rho d ζ * B + ζ * a4l_sum_C0 d ^ (ζ - 1) * h := by
    have e3 : (((d : ℝ)⁻¹) ^ 2 * A) ^ ζ = (((d : ℝ)⁻¹) ^ 2) ^ ζ * A ^ ζ :=
      Real.mul_rpow (pow_nonneg hδ0 2) hA0
    have t4 : (((d : ℝ)⁻¹) ^ 2 * A) ^ ζ ≤ ((d : ℝ)⁻¹) ^ 2 * a4l_sum_rho d ζ * B := by
      rw [e3, ← t5, mul_assoc]
      exact mul_le_mul_of_nonneg_left t3 (Real.rpow_nonneg (pow_nonneg hδ0 2) _)
    linarith
  -- multiply by `d^{−2r(u)}`
  have hkids : ((d : ℝ)⁻¹) ^ (2 * depth H X u) * (((d : ℝ)⁻¹) ^ 2 * B) =
      ∑ v ∈ a4l_sum_kids H X par u, ((d : ℝ)⁻¹) ^ (2 * depth H X v) * lSub H X d par D v ^ ζ := by
    rw [hBdef, mul_sum, mul_sum]
    refine sum_congr rfl fun v hv => ?_
    rw [(a4l_sum_mem_kids.1 hv).2.1]
    ring
  have hw0 : 0 ≤ ((d : ℝ)⁻¹) ^ (2 * depth H X u) := pow_nonneg hδ0 _
  have := mul_le_mul_of_nonneg_left hmain hw0
  rw [← hkids]
  nlinarith [this]

/-- **[Reversed parent sum]** `Σ_{u∈R} d^{−2r(u)} L_u^ζ ≤ C_B Σ_{i∈X} L_i`. -/
lemma a4l_sum_parent [DecidableRel H.Adj] {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ v, H.degree v ≤ d + 1) (hpar : IsBFSForest H X par) (H_geo_desc : GeoDescStmt d)
    {ζ : ℝ} (hζ : 1 < ζ) (D : Finset V) :
    ∑ u ∈ (univ.filter (Rooted H X) : Finset V),
        ((d : ℝ)⁻¹) ^ (2 * depth H X u) * lSub H X d par D u ^ ζ ≤
      a4l_sum_CB d ζ * ∑ i ∈ X, lSub H X d par D i := by
  obtain ⟨hδ0, -, -, -, -⟩ := a4l_sum_delta_facts hd
  set S := ∑ u ∈ (univ.filter (Rooted H X) : Finset V),
        ((d : ℝ)⁻¹) ^ (2 * depth H X u) * lSub H X d par D u ^ ζ with hSdef
  set ρ := a4l_sum_rho d ζ with hρ
  set K := ζ * a4l_sum_C0 d ^ (ζ - 1) with hK
  have hρ1 : ρ < 1 := a4l_sum_rho_lt_one hd hζ
  have hρ0 : 0 ≤ ρ := by
    rw [hρ]; unfold a4l_sum_rho; exact Real.rpow_nonneg (by positivity) _
  have hsum : S ≤ ρ * S + K * ∑ i ∈ X, lSub H X d par D i := by
    calc S ≤ ∑ u ∈ (univ.filter (Rooted H X) : Finset V),
          (ρ * ∑ v ∈ a4l_sum_kids H X par u,
              ((d : ℝ)⁻¹) ^ (2 * depth H X v) * lSub H X d par D v ^ ζ +
            K * (((d : ℝ)⁻¹) ^ (2 * depth H X u) * hWt H X d par D u)) :=
          sum_le_sum fun u hu => a4l_sum_local hd hdeg hpar H_geo_desc hζ D (a4l_sum_mem_R.1 hu)
      _ = ρ * ∑ u ∈ (univ.filter (Rooted H X) : Finset V), ∑ v ∈ a4l_sum_kids H X par u,
              ((d : ℝ)⁻¹) ^ (2 * depth H X v) * lSub H X d par D v ^ ζ +
            K * ∑ u ∈ (univ.filter (Rooted H X) : Finset V),
              ((d : ℝ)⁻¹) ^ (2 * depth H X u) * hWt H X d par D u := by
          rw [sum_add_distrib, mul_sum, mul_sum]
      _ ≤ ρ * S + K * ∑ i ∈ X, lSub H X d par D i := by
          rw [a4l_sum_roots hpar d D]
          gcongr
          exact a4l_sum_kids_sum _ fun v =>
            mul_nonneg (pow_nonneg hδ0 _) (Real.rpow_nonneg (a4l_sum_lSub_nonneg d D v) _)
  have h1ρ : 0 < 1 - ρ := by linarith
  unfold a4l_sum_CB
  rw [← hρ, ← hK, div_mul_eq_mul_div, le_div_iff₀ h1ρ]
  nlinarith

end a4l_sum_parent

/-! ## Jensen on the ancestor sum and the swap -/

section a4l_sum_anc

variable {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} {X : Finset V}
  {par : V → Option V}

/-- Reindex the ancestor sum `Σ_{k ≤ r v}` by the ancestor `u = armAt v k`. -/
lemma a4l_sum_anc_reindex (hpar : IsBFSForest H X par) {v : V} (hv : Rooted H X v)
    (φ : V → ℕ → ℝ) :
    ∑ k ∈ range (depth H X v + 1), φ (armAt H X par v k) k =
      ∑ u ∈ a4l_sum_anc H X par v, φ u (depth H X v - depth H X u) := by
  refine sum_nbij' (fun k => armAt H X par v k) (fun u => depth H X v - depth H X u)
    ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [mem_range] at hk
    rw [a4l_sum_mem_anc, a4l_sum_arm_depth hpar hv (by omega)]
    refine ⟨a4l_sum_arm_rooted hpar hv k, by omega, ?_⟩
    rw [show depth H X v - (depth H X v - k) = k by omega]
  · intro u hu
    rw [mem_range]
    omega
  · intro k hk
    rw [mem_range] at hk
    rw [a4l_sum_arm_depth hpar hv (by omega)]
    omega
  · intro u hu
    exact (a4l_sum_mem_anc.1 hu).2.2
  · intro k hk
    rw [mem_range] at hk
    rw [a4l_sum_arm_depth hpar hv (by omega), show depth H X v - (depth H X v - k) = k by omega]

/-- **[Jensen + swap]** `Σ_{v∈R} d^{−2r(v)} L̃_v^ζ ≤ 2^{ζ−1} K₃ Σ_{u∈R} d^{−2r(u)} L_u^ζ`. -/
lemma a4l_sum_jensen_swap [DecidableRel H.Adj] {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ v, H.degree v ≤ d + 1) (hpar : IsBFSForest H X par) (H_geo_desc : GeoDescStmt d)
    {ζ : ℝ} (hζ : 1 < ζ) (D : Finset V) :
    ∑ v ∈ (univ.filter (Rooted H X) : Finset V),
        ((d : ℝ)⁻¹) ^ (2 * depth H X v) * lTil H X d par D v ^ ζ ≤
      2 ^ (ζ - 1) * a4l_sum_K3 d * ∑ u ∈ (univ.filter (Rooted H X) : Finset V),
        ((d : ℝ)⁻¹) ^ (2 * depth H X u) * lSub H X d par D u ^ ζ := by
  obtain ⟨hδ0, hδh, -, h3, -⟩ := a4l_sum_delta_facts hd
  have hζ1 : 0 ≤ ζ - 1 := by linarith
  have hδ1 : (d : ℝ)⁻¹ < 1 := by linarith
  -- Jensen at each `v`
  have hJ : ∀ v, lTil H X d par D v ^ ζ ≤ 2 ^ (ζ - 1) *
      ∑ k ∈ range (depth H X v + 1),
        ((d : ℝ)⁻¹) ^ k * lSub H X d par D (armAt H X par v k) ^ ζ := by
    intro v
    have hj := a4l_sum_wjensen (range (depth H X v + 1)) (fun k => ((d : ℝ)⁻¹) ^ k)
      (fun k => lSub H X d par D (armAt H X par v k)) (fun k => pow_nonneg hδ0 k)
      (fun k => a4l_sum_lSub_nonneg d D _) hζ.le
    have hW : ∑ k ∈ range (depth H X v + 1), ((d : ℝ)⁻¹) ^ k ≤ 2 := by
      refine (a4l_sum_geom_le _ hδ0 hδ1).trans ?_
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    have hW0 : 0 ≤ ∑ k ∈ range (depth H X v + 1), ((d : ℝ)⁻¹) ^ k :=
      sum_nonneg fun k _ => pow_nonneg hδ0 k
    have hS0 : 0 ≤ ∑ k ∈ range (depth H X v + 1),
        ((d : ℝ)⁻¹) ^ k * lSub H X d par D (armAt H X par v k) ^ ζ :=
      sum_nonneg fun k _ => mul_nonneg (pow_nonneg hδ0 k)
        (Real.rpow_nonneg (a4l_sum_lSub_nonneg d D _) _)
    refine hj.trans (mul_le_mul_of_nonneg_right ?_ hS0)
    exact Real.rpow_le_rpow hW0 hW hζ1
  -- per-vertex bound, reindexed by the ancestor
  have hstep : ∀ v ∈ (univ.filter (Rooted H X) : Finset V),
      ((d : ℝ)⁻¹) ^ (2 * depth H X v) * lTil H X d par D v ^ ζ ≤
        2 ^ (ζ - 1) * ∑ u ∈ a4l_sum_anc H X par v,
          ((d : ℝ)⁻¹) ^ (2 * depth H X v) * ((d : ℝ)⁻¹) ^ (depth H X v - depth H X u) *
            lSub H X d par D u ^ ζ := by
    intro v hv
    have hv' := a4l_sum_mem_R.1 hv
    have hre := a4l_sum_anc_reindex hpar hv' (fun u k =>
      ((d : ℝ)⁻¹) ^ (2 * depth H X v) * ((d : ℝ)⁻¹) ^ k * lSub H X d par D u ^ ζ)
    rw [← hre]
    calc ((d : ℝ)⁻¹) ^ (2 * depth H X v) * lTil H X d par D v ^ ζ
        ≤ ((d : ℝ)⁻¹) ^ (2 * depth H X v) * (2 ^ (ζ - 1) *
            ∑ k ∈ range (depth H X v + 1),
              ((d : ℝ)⁻¹) ^ k * lSub H X d par D (armAt H X par v k) ^ ζ) :=
          mul_le_mul_of_nonneg_left (hJ v) (pow_nonneg hδ0 _)
      _ = 2 ^ (ζ - 1) * ∑ k ∈ range (depth H X v + 1),
            ((d : ℝ)⁻¹) ^ (2 * depth H X v) * ((d : ℝ)⁻¹) ^ k *
              lSub H X d par D (armAt H X par v k) ^ ζ := by
          rw [mul_sum, mul_sum, mul_sum]
          refine sum_congr rfl fun k _ => ?_
          ring
  calc ∑ v ∈ (univ.filter (Rooted H X) : Finset V),
        ((d : ℝ)⁻¹) ^ (2 * depth H X v) * lTil H X d par D v ^ ζ
      ≤ ∑ v ∈ (univ.filter (Rooted H X) : Finset V), 2 ^ (ζ - 1) * ∑ u ∈ a4l_sum_anc H X par v,
          ((d : ℝ)⁻¹) ^ (2 * depth H X v) * ((d : ℝ)⁻¹) ^ (depth H X v - depth H X u) *
            lSub H X d par D u ^ ζ := sum_le_sum hstep
    _ = 2 ^ (ζ - 1) * ∑ u ∈ (univ.filter (Rooted H X) : Finset V),
          ∑ v ∈ a4l_sum_desc H X par u,
          ((d : ℝ)⁻¹) ^ (2 * depth H X v) * ((d : ℝ)⁻¹) ^ (depth H X v - depth H X u) *
            lSub H X d par D u ^ ζ := by
        rw [← mul_sum]
        congr 1
        refine sum_comm' fun v u => ?_
        rw [a4l_sum_mem_R, a4l_sum_mem_anc, a4l_sum_mem_desc, a4l_sum_mem_R]
        tauto
    _ = 2 ^ (ζ - 1) * ∑ u ∈ (univ.filter (Rooted H X) : Finset V),
          ((d : ℝ)⁻¹) ^ (2 * depth H X u) * lSub H X d par D u ^ ζ *
            ∑ v ∈ a4l_sum_desc H X par u, (((d : ℝ)⁻¹) ^ 3) ^ (depth H X v - depth H X u) := by
        congr 1
        refine sum_congr rfl fun u _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun v hv => ?_
        obtain ⟨-, hle, -⟩ := a4l_sum_mem_desc.1 hv
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hle
        rw [hm, Nat.add_sub_cancel_left]
        ring
    _ ≤ 2 ^ (ζ - 1) * ∑ u ∈ (univ.filter (Rooted H X) : Finset V),
          ((d : ℝ)⁻¹) ^ (2 * depth H X u) * lSub H X d par D u ^ ζ * a4l_sum_K3 d := by
        gcongr with u hu
        · exact mul_nonneg (pow_nonneg hδ0 _) (Real.rpow_nonneg (a4l_sum_lSub_nonneg d D u) _)
        · exact a4l_sum_desc_geom hdeg hpar H_geo_desc u (pow_nonneg hδ0 3) h3
    _ = 2 ^ (ζ - 1) * a4l_sum_K3 d * ∑ u ∈ (univ.filter (Rooted H X) : Finset V),
          ((d : ℝ)⁻¹) ^ (2 * depth H X u) * lSub H X d par D u ^ ζ := by
        rw [← sum_mul]
        ring

end a4l_sum_anc

/-! ## The node theorem -/

/-- **[A4L-SUM] `a4l_sum`** (arms.md:83–89 "pad the children to `d` with zeros and use
`d^{−2}Σ_{v:v^−=u}L_v^ζ ≥ d^{ζ−1}(L_u−h_u)^ζ ≥ d^{ζ−1}L_u^ζ−Ch_u`"), from the interface hypothesis
`H_geo_desc : GeoDescStmt d` (the `may_assume` of this node). The constant is
`a4l_sum_C d ζ = 2^{ζ−1} K₃ C_B`. -/
theorem a4l_sum_proof {d : ℕ} (hd : 2 ≤ d)
    (H_geo_desc : GeoDescStmt d) :
    A4LSumStmt d := by
  intro ζ hζ
  refine ⟨a4l_sum_C d ζ, a4l_sum_C_nonneg hd hζ, ?_⟩
  intro V instF instD H instA X par hdeg hpar D
  calc ∑ v ∈ (univ.filter (Rooted H X) : Finset V),
        ((d : ℝ)⁻¹) ^ (2 * depth H X v) * lTil H X d par D v ^ ζ
      ≤ 2 ^ (ζ - 1) * a4l_sum_K3 d * ∑ u ∈ (univ.filter (Rooted H X) : Finset V),
        ((d : ℝ)⁻¹) ^ (2 * depth H X u) * lSub H X d par D u ^ ζ :=
        a4l_sum_jensen_swap hd hdeg hpar H_geo_desc hζ D
    _ ≤ 2 ^ (ζ - 1) * a4l_sum_K3 d * (a4l_sum_CB d ζ * ∑ i ∈ X, lSub H X d par D i) := by
        have : 0 ≤ 2 ^ (ζ - 1) * a4l_sum_K3 d := by
          have := a4l_sum_K3_nonneg hd
          positivity
        exact mul_le_mul_of_nonneg_left (a4l_sum_parent hd hdeg hpar H_geo_desc hζ D) this
    _ = a4l_sum_C d ζ * ∑ i ∈ X, lSub H X d par D i := by
        unfold a4l_sum_C
        ring

/-- **[A4L-SUM] `a4l_sum`** (arms.md:83–89): the plan signature (`PlanSigs.lean`), `may_assume`
`geo_desc` as the explicit binder `H_geo_desc`; equal to `a4l_sum_proof`. -/
theorem a4l_sum {d : ℕ} (hd : 2 ≤ d)
    (H_geo_desc : GeoDescStmt d) :
    A4LSumStmt d := a4l_sum_proof hd H_geo_desc

end N
end SCArms
end CritFPTAS
