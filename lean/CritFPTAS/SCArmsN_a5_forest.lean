import CritFPTAS.SCArmsDefsPlan
import CritFPTAS.SCArmsN_a6_alg

/-!
# SC-ARMS sub-node [A5-FOREST] `a5_forest`: proof (`N.a5_forest`, the frozen type `A5ForestStmt d`)

arms.md:100 "First remove the surviving chords from `J`. For this forest law the occupancy of a
child with its parent vacant is its forward cavity probability `a`. On each path the product of
`k`'s equals the product of the child `a`'s times the square root of the ratio of the spin
variances at the start and finish. … The product of child `a`'s is itself comparable to the
product of the angular derivatives `√(a_parent a_child)`, by telescoping. Thus the summed squares
cost at most `C d^{−s}` by (C5)". Frozen statement: `A5ForestStmt` (`SCArmsDefsPlan.lean:384`,
sha256 `805de1f548c528563601b50dfcefbfb7fa00340f3f1ee38b9d4ba15f554049f8`); template theorem
`a5_forest` (`SCArmsSubNodes.lean:87`).

**Proof.** Write `F = forestG H par`, `p = hcOcc F act J`, and for every vertex `w` let `D(w)` be
the vertices of `J` that are descendants of `w` (offset `k`, `armAt · k = w`) and
`a(w) = hcOcc F act D(w) w` (the forward cavity occupancy of the subtree of `w`).
1. *Locality* (general graph): if no edge joins `A ⊆ T` to `T ∖ A` then
   `Zw(T) = Zw(A) Zw(T ∖ A)` and `hcOcc T c = hcOcc A c` for `c ∈ A` (`a5_forest_Zw_union`,
   `a5_forest_hcOcc_local`).
2. *Tree recursion*: `D(w) − w` is the disjoint, mutually non-adjacent union of the `D(c)` over the
   children `c` of `w`, and `D(w) − N_F[w]` that of the `D(c) − c`; hence
   `a(w) = λ_w / (∏_c (1 − a(c))⁻¹ + λ_w)` (`a5_forest_a_rec`). For a child `c` of `w`,
   `p(c) = a(c)(1 − p(w))` (`a5_forest_p_child`); at a vertex without parent `p = a`.
3. *(C5)*: `CritFPTAS.angular_contraction_le` (children padded to `d` slots with `0`) gives
   `d · a(w) Σ_c a(c) ≤ 1` at a vertex with a parent (at most `d` children); a vertex without parent
   has at most `d + 1` children and `a(w) Σ_c a(c) ≤ d + 1`. Induction on `s` gives
   `Σ_{x at offset s below w} ∏ a_parent a_child ≤ d(d+1) d^{−s}` (`a5_forest_dW_all`).
4. *Telescoping* (`SCArms.a6_prod`): along the arm `x = y_0, …, y_s = v` inside `J`,
   `(∏ k)² = V(p_v)/V(p_x) (∏_{k<s} a(y_k))²` and `(∏_{k<s} a(y_k))² a(y_s) = a(y_0) ∏ a_k a_{k+1}`;
   with `V(p_x) = a(x)(1 − p_{y_1})(1 − p_x)`, `V(p_v) ≤ p_v ≤ a(v)` and `1 − p ≥ 1/(1+λ_c)`
   (`SCGen.vacf_bounds`) this is `≤ (1+λ_c)² ∏ a_parent a_child`. An arm leaving `J` has a factor
   `p = 0` (`SCClock.hcOcc_of_notMem`). The lower bound `λ_min` makes the occupancies on the arm
   positive (`a6_prod` needs `0 < p`).
The constant is `C = (1+λ_c)² d (d+1)` (independent of `λ_min`).

No `may_assume`, no interface binders. Imports only the sorry-free `SCArmsDefsPlan` and the proved
`SCArmsN_a6_alg` (for `a6_prod`). Helpers are prefixed `a5_forest_`. The forest facts
`a5_forest_depth_of_mem`, `a5_forest_rooted_of_adj`, `a5_forest_par_some`, `a5_forest_iter` and the
children bounds are adapted (copied with the prefix) from `SCArmsN_geo_desc.lean`
(`geo_desc_depth_of_mem`, …, `geo_desc_kids_card_of_par`), not imported (another node file).
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

noncomputable section

namespace CritFPTAS
namespace SCArms
namespace N

open Finset SimpleGraph SCForest SCClock

/-! ## 1. Hard-core locality on a general graph -/

section a5_forest_local

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma a5_forest_indepSets_empty : indepSets G (∅ : Finset V) = {∅} := by
  ext I
  rw [mem_indepSets, mem_singleton]
  constructor
  · rintro ⟨h, -⟩
    exact subset_empty.1 h
  · rintro rfl
    exact ⟨empty_subset _, fun x hx => absurd hx (notMem_empty x)⟩

lemma a5_forest_Zw_empty (b : V → ℝ) : Zw G b ∅ = 1 := by
  unfold Zw
  rw [a5_forest_indepSets_empty, sum_singleton, prod_empty]

/-- `Zw` is multiplicative over a disjoint union with no edges across. -/
lemma a5_forest_Zw_union_aux (b : V → ℝ) (A : Finset V) :
    ∀ (n : ℕ) (B : Finset V), B.card ≤ n → Disjoint A B → (∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y) →
      Zw G b (A ∪ B) = Zw G b A * Zw G b B := by
  intro n
  induction n with
  | zero =>
    intro B hB _ _
    have : B = ∅ := card_eq_zero.1 (Nat.le_zero.1 hB)
    subst this
    rw [union_empty, a5_forest_Zw_empty, mul_one]
  | succ n ih =>
    intro B hB hdisj hno
    rcases B.eq_empty_or_nonempty with hBe | ⟨v, hv⟩
    · subst hBe
      rw [union_empty, a5_forest_Zw_empty, mul_one]
    · have hvA : v ∉ A := fun h => Finset.disjoint_left.1 hdisj h hv
      have hvAB : v ∈ A ∪ B := mem_union_right _ hv
      have he : (A ∪ B).erase v = A ∪ B.erase v := by
        ext x
        simp only [mem_erase, mem_union]
        constructor
        · rintro ⟨hxv, hx | hx⟩
          · exact Or.inl hx
          · exact Or.inr ⟨hxv, hx⟩
        · rintro (hx | ⟨hxv, hx⟩)
          · exact ⟨fun h => hvA (h ▸ hx), Or.inl hx⟩
          · exact ⟨hxv, Or.inr hx⟩
      have hn : delN G (A ∪ B) v = A ∪ delN G B v := by
        ext x
        simp only [delN, mem_filter, mem_erase, mem_union]
        constructor
        · rintro ⟨⟨hxv, hx | hx⟩, hadj⟩
          · exact Or.inl hx
          · exact Or.inr ⟨⟨hxv, hx⟩, hadj⟩
        · rintro (hx | ⟨⟨hxv, hx⟩, hadj⟩)
          · exact ⟨⟨fun h => hvA (h ▸ hx), Or.inl hx⟩, fun h => hno x hx v hv h.symm⟩
          · exact ⟨⟨hxv, Or.inr hx⟩, hadj⟩
      have hsub1 : B.erase v ⊆ B := erase_subset v B
      have hsub2 : delN G B v ⊆ B := fun x hx => by
        simp only [delN, mem_filter, mem_erase] at hx
        exact hx.1.2
      have hc1 : (B.erase v).card ≤ n := by rw [card_erase_of_mem hv]; omega
      have hc2 : (delN G B v).card ≤ n := by
        have : delN G B v ⊆ B.erase v := fun x hx => by
          simp only [delN, mem_filter] at hx
          exact hx.1
        exact (card_le_card this).trans hc1
      rw [Zw_delete b hvAB, he, hn,
        ih _ hc1 (disjoint_of_subset_right hsub1 hdisj) (fun x hx y hy => hno x hx y (hsub1 hy)),
        ih _ hc2 (disjoint_of_subset_right hsub2 hdisj) (fun x hx y hy => hno x hx y (hsub2 hy)),
        Zw_delete b hv (T := B)]
      ring

lemma a5_forest_Zw_union (b : V → ℝ) {A B : Finset V} (hdisj : Disjoint A B)
    (hno : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y) : Zw G b (A ∪ B) = Zw G b A * Zw G b B :=
  a5_forest_Zw_union_aux b A B.card B le_rfl hdisj hno

/-- `Zw` of a union of pairwise disjoint, mutually non-adjacent pieces is the product. -/
lemma a5_forest_Zw_biUnion (b : V → ℝ) {ι : Type*} [DecidableEq ι] (E : ι → Finset V)
    (S : Finset ι) (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (E i) (E j))
    (hno : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ x ∈ E i, ∀ y ∈ E j, ¬ G.Adj x y) :
    Zw G b (S.biUnion E) = ∏ i ∈ S, Zw G b (E i) := by
  induction S using Finset.induction_on with
  | empty => simp [a5_forest_Zw_empty]
  | insert i S hi ih =>
    rw [biUnion_insert, prod_insert hi]
    have hd' : Disjoint (E i) (S.biUnion E) := by
      rw [disjoint_biUnion_right]
      intro j hj
      exact hdisj i (mem_insert_self i S) j (mem_insert_of_mem hj) (fun h => hi (h ▸ hj))
    have hn' : ∀ x ∈ E i, ∀ y ∈ S.biUnion E, ¬ G.Adj x y := by
      intro x hx y hy
      obtain ⟨j, hj, hyj⟩ := mem_biUnion.1 hy
      exact hno i (mem_insert_self i S) j (mem_insert_of_mem hj) (fun h => hi (h ▸ hj)) x hx y hyj
    rw [a5_forest_Zw_union b hd' hn', ih (fun i hi j hj => hdisj i (mem_insert_of_mem hi) j
      (mem_insert_of_mem hj)) (fun i hi j hj => hno i (mem_insert_of_mem hi) j
      (mem_insert_of_mem hj))]

/-- **Locality.** If no edge joins `A ⊆ T` to `T ∖ A`, the occupancy of `c ∈ A` in `T` is that in
`A`. -/
lemma a5_forest_hcOcc_local {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) {A T : Finset V} (hAT : A ⊆ T)
    {c : V} (hc : c ∈ A) (hno : ∀ x ∈ A, ∀ y ∈ T, y ∉ A → ¬ G.Adj x y) :
    hcOcc G b T c = hcOcc G b A c := by
  have hT : A ∪ T \ A = T := union_sdiff_of_subset hAT
  have hdisj : Disjoint A (T \ A) := disjoint_sdiff
  have hnoB : ∀ x ∈ A, ∀ y ∈ T \ A, ¬ G.Adj x y := fun x hx y hy =>
    hno x hx y (mem_sdiff.1 hy).1 (mem_sdiff.1 hy).2
  have hcT : c ∈ T := hAT hc
  have hsubN : delN G A c ⊆ A := fun x hx => by
    simp only [delN, mem_filter, mem_erase] at hx
    exact hx.1.2
  have hdel : delN G T c = delN G A c ∪ T \ A := by
    ext x
    simp only [delN, mem_filter, mem_erase, mem_union, mem_sdiff]
    constructor
    · rintro ⟨⟨hxc, hxT⟩, hadj⟩
      by_cases hxA : x ∈ A
      · exact Or.inl ⟨⟨hxc, hxA⟩, hadj⟩
      · exact Or.inr ⟨hxT, hxA⟩
    · rintro (⟨⟨hxc, hxA⟩, hadj⟩ | ⟨hxT, hxA⟩)
      · exact ⟨⟨hxc, hAT hxA⟩, hadj⟩
      · exact ⟨⟨fun h => hxA (h ▸ hc), hxT⟩, hnoB c hc x (mem_sdiff.2 ⟨hxT, hxA⟩)⟩
  have hZT : Zw G b T = Zw G b A * Zw G b (T \ A) := by
    conv_lhs => rw [← hT]
    exact a5_forest_Zw_union b hdisj hnoB
  have hZN : Zw G b (delN G T c) = Zw G b (delN G A c) * Zw G b (T \ A) := by
    rw [hdel]
    exact a5_forest_Zw_union b (disjoint_of_subset_left hsubN hdisj)
      (fun x hx y hy => hnoB x (hsubN hx) y hy)
  rw [hcOcc_eq hb hcT, hcOcc_eq hb hc, hZT, hZN]
  have h1 := (Zw_pos (G := G) hb (T \ A)).ne'
  have h2 := (Zw_pos (G := G) hb A).ne'
  field_simp

lemma a5_forest_hcOcc_nonneg {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (T : Finset V) (z : V) :
    0 ≤ hcOcc G b T z := by
  by_cases hz : z ∈ T
  · rw [hcOcc_eq hb hz]
    exact div_nonneg (mul_nonneg (hb z) (Zw_pos hb _).le) (Zw_pos hb _).le
  · rw [hcOcc_of_notMem _ hz]

lemma a5_forest_hcOcc_pos {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) {T : Finset V} {z : V} (hz : z ∈ T)
    (hbz : 0 < b z) : 0 < hcOcc G b T z := by
  rw [hcOcc_eq hb hz]
  exact div_pos (mul_pos hbz (Zw_pos hb _)) (Zw_pos hb _)

lemma a5_forest_one_sub_hcOcc {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) {T : Finset V} {z : V}
    (hz : z ∈ T) : 1 - hcOcc G b T z = Zw G b (T.erase z) / Zw G b T := by
  have hZ := (Zw_pos (G := G) hb T).ne'
  have hdel := Zw_delete (G := G) b hz
  rw [hcOcc_eq hb hz, eq_div_iff hZ, sub_mul, div_mul_cancel₀ _ hZ, one_mul]
  linarith

lemma a5_forest_Zw_erase_eq {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (T : Finset V) (z : V) :
    Zw G b (T.erase z) = Zw G b T * (1 - hcOcc G b T z) := by
  by_cases hz : z ∈ T
  · rw [a5_forest_one_sub_hcOcc hb hz]
    have hZ := (Zw_pos (G := G) hb T).ne'
    field_simp
  · rw [erase_eq_of_notMem hz, hcOcc_of_notMem _ hz, sub_zero, mul_one]

/-- `1 − p ≥ 1/(1+λ)` at activities in `[0, λ]` (`SCGen.vacf_bounds`). -/
lemma a5_forest_one_sub_ge {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) {lam : ℝ} (hbl : ∀ v, b v ≤ lam)
    (T : Finset V) (z : V) : 1 / (1 + lam) ≤ 1 - hcOcc G b T z := by
  have hlam : 0 ≤ lam := (hb z).trans (hbl z)
  by_cases hz : z ∈ T
  · rw [a5_forest_one_sub_hcOcc hb hz]
    exact (SCGen.vacf_bounds (G := G) hb hbl T z).1
  · rw [hcOcc_of_notMem _ hz, sub_zero, div_le_one (by linarith)]
    linarith

lemma a5_forest_hcOcc_lt_one {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) {lam : ℝ} (hbl : ∀ v, b v ≤ lam)
    (T : Finset V) (z : V) : hcOcc G b T z < 1 := by
  have hlam : 0 ≤ lam := (hb z).trans (hbl z)
  have h := a5_forest_one_sub_ge (G := G) hb hbl T z
  have : 0 < 1 / (1 + lam) := by positivity
  linarith

end a5_forest_local

/-! ## 2. Padding the children to `d` slots for (C5) -/

lemma a5_forest_sum_fin_pad {α : Type*} (g : α → ℝ) (L : List α) {k : ℕ} (hk : L.length ≤ k) :
    ∑ i : Fin k, ((L[(i : ℕ)]?).map g).getD 0 = (L.map g).sum := by
  induction L generalizing k with
  | nil => simp
  | cons a L ih =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getElem?_cons_zero, Fin.val_succ, List.getElem?_cons_succ,
      List.map_cons, List.sum_cons]
    rw [ih (by simp at hk; omega)]
    rfl

/-- **(C5) on a finite set of children** (`CritFPTAS.angular_contraction_le`, padded with zeros):
at most `d` children with occupancies in `[0,1)`, parent activity in `[0, λ_c]`. -/
lemma a5_forest_ang_pad {d : ℕ} (hd : 2 ≤ d) {ι : Type*} (S : Finset ι) (hS : S.card ≤ d)
    (q : ι → ℝ) (h0 : ∀ i ∈ S, 0 ≤ q i) (h1 : ∀ i ∈ S, q i < 1) {lam : ℝ} (hl0 : 0 ≤ lam)
    (hl : lam ≤ lamc d) :
    (d : ℝ) * (lam / ((∏ i ∈ S, (1 - q i)⁻¹) + lam)) * ∑ i ∈ S, q i ≤ 1 := by
  have hL : S.toList.length ≤ d := by rw [Finset.length_toList]; exact hS
  have hmem : ∀ (i : Fin d) (c : ι), S.toList[(i : ℕ)]? = some c → c ∈ S := fun i c h =>
    Finset.mem_toList.1 (List.mem_of_getElem? h)
  set pp : Fin d → ℝ := fun i => ((S.toList[(i : ℕ)]?).map q).getD 0 with hpp
  have hpp0 : ∀ i, 0 ≤ pp i := by
    intro i
    simp only [hpp]
    cases h : S.toList[(i : ℕ)]? with
    | none => simp
    | some c => simpa using h0 c (hmem i c h)
  have hpp1 : ∀ i, pp i < 1 := by
    intro i
    simp only [hpp]
    cases h : S.toList[(i : ℕ)]? with
    | none => simp
    | some c => simpa using h1 c (hmem i c h)
  have hprod : ∏ i, (1 - pp i)⁻¹ = ∏ c ∈ S, (1 - q c)⁻¹ := by
    have : ∀ i, (1 - pp i)⁻¹ = ((S.toList[(i : ℕ)]?).map (fun c => (1 - q c)⁻¹)).getD 1 := by
      intro i
      simp only [hpp]
      cases S.toList[(i : ℕ)]? <;> simp
    simp_rw [this]
    rw [SCGen.prod_fin_pad _ _ hL, Finset.prod_map_toList]
  have hsum : ∑ i, pp i = ∑ c ∈ S, q c := by
    simp only [hpp]
    rw [a5_forest_sum_fin_pad _ _ hL, Finset.sum_map_toList]
  have := angular_contraction_le hd pp hpp0 hpp1 hl0 hl
  rwa [hprod, hsum] at this

/-! ## 3. Forest combinatorics -/

section a5_forest_geo

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} {X : Finset V}
  {par : V → Option V}

lemma a5_forest_depth_of_mem {x : V} (hx : x ∈ X) : depth H X x = 0 :=
  Nat.le_zero.1 (Nat.sInf_le ⟨x, hx, Walk.nil, rfl⟩)

lemma a5_forest_rooted_of_adj {x y : V} (h : H.Adj x y) (hy : Rooted H X y) : Rooted H X x := by
  obtain ⟨i, hi, hr⟩ := hy
  exact ⟨i, hi, h.reachable.trans hr⟩

lemma a5_forest_depth_unrooted {x : V} (hx : ¬ Rooted H X x) : depth H X x = 0 := by
  unfold depth
  have : {r : ℕ | ∃ i ∈ X, ∃ p : H.Walk x i, p.length = r} = ∅ := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨i, hi, p, -⟩
    exact hx ⟨i, hi, p.reachable⟩
  rw [this, Nat.sInf_empty]

/-- A vertex with a parent: the parent is a neighbour one level closer to `X`. -/
lemma a5_forest_par_some (hpar : IsBFSForest H X par) {c u : V} (h : par c = some u) :
    H.Adj c u ∧ depth H X u + 1 = depth H X c := by
  by_cases hc : Rooted H X c ∧ c ∉ X
  · obtain ⟨y, hy, hadj, hd⟩ := (hpar c).1 hc
    rw [h, Option.some.injEq] at hy
    subst hy
    exact ⟨hadj, hd⟩
  · have : c ∈ X ∨ ¬ Rooted H X c := by tauto
    rw [(hpar c).2 this] at h
    exact absurd h (by simp)

/-- The arm `f^[k] x` of a rooted vertex stays rooted and climbs one level per step. -/
lemma a5_forest_iter (hpar : IsBFSForest H X par) {x : V} (hx : Rooted H X x) :
    ∀ k, k ≤ depth H X x →
      Rooted H X ((fun y => (par y).getD y)^[k] x) ∧
        depth H X ((fun y => (par y).getD y)^[k] x) + k = depth H X x
  | 0, _ => by simp [hx]
  | k + 1, hk => by
    obtain ⟨hr, hd⟩ := a5_forest_iter hpar hx k (by omega)
    have hnot : (fun y => (par y).getD y)^[k] x ∉ X := fun h => by
      rw [a5_forest_depth_of_mem h] at hd; omega
    obtain ⟨y, hy, hadj, hdy⟩ := (hpar _).1 ⟨hr, hnot⟩
    have hstep : (fun y => (par y).getD y)^[k + 1] x = y := by
      rw [Function.iterate_succ_apply', hy]; rfl
    rw [hstep]
    exact ⟨a5_forest_rooted_of_adj hadj.symm hr, by omega⟩

lemma a5_forest_armAt_eq (H : SimpleGraph V) (X : Finset V) (par : V → Option V) (x : V) (k : ℕ)
    (hk : k ≤ depth H X x) :
    armAt H X par x k = (fun y => (par y).getD y)^[k] x := by
  unfold armAt
  rw [Nat.min_eq_left hk]

lemma a5_forest_armAt_zero (x : V) : armAt H X par x 0 = x := by
  simp [armAt]

/-- `y` is a descendant of `w` (`w` included): `y` lies `k` levels below `w` on the arm of `y`. -/
def a5_forest_Dsc (H : SimpleGraph V) (X : Finset V) (par : V → Option V) (w y : V) : Prop :=
  ∃ k, depth H X y = depth H X w + k ∧ armAt H X par y k = w

lemma a5_forest_Dsc_refl (w : V) : a5_forest_Dsc H X par w w :=
  ⟨0, rfl, a5_forest_armAt_zero w⟩

lemma a5_forest_Dsc_depth {w y : V} (h : a5_forest_Dsc H X par w y) :
    depth H X w ≤ depth H X y := by
  obtain ⟨k, hd, -⟩ := h
  omega

/-- A descendant of a child is a descendant of the parent. -/
lemma a5_forest_Dsc_up (hpar : IsBFSForest H X par) {c w y : V} (hc : par c = some w)
    (h : a5_forest_Dsc H X par c y) : a5_forest_Dsc H X par w y := by
  obtain ⟨k, hd, ha⟩ := h
  have hcw := (a5_forest_par_some hpar hc).2
  refine ⟨k + 1, by omega, ?_⟩
  rw [a5_forest_armAt_eq H X par y (k + 1) (by omega), Function.iterate_succ_apply',
    ← a5_forest_armAt_eq H X par y k (by omega), ha]
  simp [hc]

/-- A child of a descendant is a descendant. -/
lemma a5_forest_Dsc_down (hpar : IsBFSForest H X par) {c y z : V} (hz : par z = some y)
    (h : a5_forest_Dsc H X par c y) : a5_forest_Dsc H X par c z := by
  obtain ⟨k, hd, ha⟩ := h
  have hzy := (a5_forest_par_some hpar hz).2
  refine ⟨k + 1, by omega, ?_⟩
  rw [a5_forest_armAt_eq H X par z (k + 1) (by omega), Function.iterate_succ_apply]
  have : (par z).getD z = y := by simp [hz]
  rw [this, ← a5_forest_armAt_eq H X par y k (by omega), ha]

/-- The parent of a proper descendant is a descendant. -/
lemma a5_forest_Dsc_par (hpar : IsBFSForest H X par) {c y z : V} (hy : par y = some z)
    (h : a5_forest_Dsc H X par c y) (hyc : y ≠ c) : a5_forest_Dsc H X par c z := by
  obtain ⟨k, hd, ha⟩ := h
  have hyz := (a5_forest_par_some hpar hy).2
  cases k with
  | zero => exact absurd (by rw [a5_forest_armAt_zero] at ha; exact ha) hyc
  | succ k =>
    refine ⟨k, by omega, ?_⟩
    rw [a5_forest_armAt_eq H X par z k (by omega)]
    rw [a5_forest_armAt_eq H X par y (k + 1) (by omega), Function.iterate_succ_apply] at ha
    have : (par y).getD y = z := by simp [hy]
    rwa [this] at ha

lemma a5_forest_Dsc_unique {c c' y : V} (h : a5_forest_Dsc H X par c y)
    (h' : a5_forest_Dsc H X par c' y) (hdep : depth H X c = depth H X c') : c = c' := by
  obtain ⟨k, hd, ha⟩ := h
  obtain ⟨k', hd', ha'⟩ := h'
  have : k = k' := by omega
  subst this
  rw [← ha, ← ha']

/-- A proper descendant of `w` is a descendant of a child of `w`. -/
lemma a5_forest_Dsc_split (hpar : IsBFSForest H X par) {w y : V} (h : a5_forest_Dsc H X par w y)
    (hyw : y ≠ w) : ∃ c, par c = some w ∧ a5_forest_Dsc H X par c y := by
  obtain ⟨k, hd, ha⟩ := h
  cases k with
  | zero => exact absurd (by rw [a5_forest_armAt_zero] at ha; exact ha) hyw
  | succ k =>
    have hr : Rooted H X y := by
      by_contra hn
      rw [a5_forest_depth_unrooted hn] at hd
      omega
    obtain ⟨hcr, hcd⟩ := a5_forest_iter hpar hr k (by omega)
    have hcX : (fun y => (par y).getD y)^[k] y ∉ X := fun h => by
      rw [a5_forest_depth_of_mem h] at hcd; omega
    obtain ⟨z, hz, -, hzd⟩ := (hpar _).1 ⟨hcr, hcX⟩
    have hzw : z = w := by
      rw [a5_forest_armAt_eq H X par y (k + 1) (by omega), Function.iterate_succ_apply'] at ha
      rw [hz] at ha
      exact ha
    subst hzw
    exact ⟨_, hz, k, by omega, a5_forest_armAt_eq H X par y k (by omega)⟩

open Classical in
/-- The children of `w` in the forest `par`. -/
def a5_forest_kids (par : V → Option V) (w : V) : Finset V :=
  univ.filter (fun c => par c = some w)

lemma a5_forest_mem_kids {w c : V} : c ∈ a5_forest_kids par w ↔ par c = some w := by
  unfold a5_forest_kids
  simp only [mem_filter, mem_univ, true_and]

lemma a5_forest_kids_sub (hpar : IsBFSForest H X par) [DecidableRel H.Adj] (u : V) :
    a5_forest_kids par u ⊆ H.neighborFinset u := by
  intro c hc
  rw [mem_neighborFinset]
  exact (a5_forest_par_some hpar (a5_forest_mem_kids.1 hc)).1.symm

lemma a5_forest_kids_card [DecidableRel H.Adj] {d : ℕ} (hdeg : ∀ v, H.degree v ≤ d + 1)
    (hpar : IsBFSForest H X par) (u : V) : (a5_forest_kids par u).card ≤ d + 1 :=
  (card_le_card (a5_forest_kids_sub hpar u)).trans ((card_neighborFinset_eq_degree H u).le.trans
    (hdeg u))

/-- A vertex with a parent `y` has at most `d` children. -/
lemma a5_forest_kids_card_of_par [DecidableRel H.Adj] {d : ℕ} (hdeg : ∀ v, H.degree v ≤ d + 1)
    (hpar : IsBFSForest H X par) {u y : V} (hu : par u = some y) :
    (a5_forest_kids par u).card ≤ d := by
  obtain ⟨huy, hdu⟩ := a5_forest_par_some hpar hu
  have hy : y ∈ H.neighborFinset u := (mem_neighborFinset H u y).2 huy
  have hsub : a5_forest_kids par u ⊆ (H.neighborFinset u).erase y := by
    intro c hc
    have hcu := a5_forest_mem_kids.1 hc
    refine mem_erase.2 ⟨fun hcy => ?_, a5_forest_kids_sub hpar u hc⟩
    subst hcy
    have := (a5_forest_par_some hpar hcu).2
    omega
  have h1 := card_le_card hsub
  rw [card_erase_of_mem hy, card_neighborFinset_eq_degree] at h1
  have := hdeg u
  omega

open Classical in
/-- `D(w)`: the vertices of `J` descending from `w` (the subtree of `w` inside `J`). -/
def a5_forest_D (H : SimpleGraph V) (X : Finset V) (par : V → Option V) (J : Finset V) (w : V) :
    Finset V :=
  J.filter (a5_forest_Dsc H X par w)

lemma a5_forest_mem_D {J : Finset V} {w y : V} :
    y ∈ a5_forest_D H X par J w ↔ y ∈ J ∧ a5_forest_Dsc H X par w y := by
  classical
  unfold a5_forest_D
  rw [mem_filter]

lemma a5_forest_D_sub (J : Finset V) (w : V) : a5_forest_D H X par J w ⊆ J := fun _ hy =>
  (a5_forest_mem_D.1 hy).1

lemma a5_forest_D_erase (hpar : IsBFSForest H X par) (J : Finset V) (w : V) :
    (a5_forest_D H X par J w).erase w =
      (a5_forest_kids par w).biUnion (a5_forest_D H X par J) := by
  ext y
  simp only [mem_erase, mem_biUnion, a5_forest_mem_D, a5_forest_mem_kids]
  constructor
  · rintro ⟨hyw, hyJ, hd⟩
    obtain ⟨c, hc, hcy⟩ := a5_forest_Dsc_split hpar hd hyw
    exact ⟨c, hc, hyJ, hcy⟩
  · rintro ⟨c, hc, hyJ, hcy⟩
    refine ⟨fun hyw => ?_, hyJ, a5_forest_Dsc_up hpar hc hcy⟩
    subst hyw
    have h1 := a5_forest_Dsc_depth hcy
    have h2 := (a5_forest_par_some hpar hc).2
    omega

/-- Two children with a common descendant coincide. -/
lemma a5_forest_kids_eq (hpar : IsBFSForest H X par) {J : Finset V} {w c c' y : V}
    (hc : par c = some w) (hc' : par c' = some w) (hy : y ∈ a5_forest_D H X par J c)
    (hy' : y ∈ a5_forest_D H X par J c') : c = c' :=
  a5_forest_Dsc_unique (a5_forest_mem_D.1 hy).2 (a5_forest_mem_D.1 hy').2 (by
    have := (a5_forest_par_some hpar hc).2
    have := (a5_forest_par_some hpar hc').2
    omega)

/-- A forest edge `y → par y = z` between the subtrees of two children forces the children to
coincide. -/
lemma a5_forest_kids_eq_of_par (hpar : IsBFSForest H X par) {J : Finset V} {w c c' y z : V}
    (hc : par c = some w) (hc' : par c' = some w) (hy : y ∈ a5_forest_D H X par J c)
    (hz : z ∈ a5_forest_D H X par J c') (hyz : par y = some z) : c = c' := by
  by_cases hyc : y = c
  · subst hyc
    rw [hc, Option.some.injEq] at hyz
    subst hyz
    exfalso
    have h1 := a5_forest_Dsc_depth (a5_forest_mem_D.1 hz).2
    have h2 := (a5_forest_par_some hpar hc').2
    omega
  · have hzc : a5_forest_Dsc H X par c z := a5_forest_Dsc_par hpar hyz (a5_forest_mem_D.1 hy).2 hyc
    exact a5_forest_Dsc_unique hzc (a5_forest_mem_D.1 hz).2 (by
      have := (a5_forest_par_some hpar hc).2
      have := (a5_forest_par_some hpar hc').2
      omega)

lemma a5_forest_kids_disj (hpar : IsBFSForest H X par) (J : Finset V) (w : V) :
    ∀ i ∈ a5_forest_kids par w, ∀ j ∈ a5_forest_kids par w, i ≠ j →
      Disjoint (a5_forest_D H X par J i) (a5_forest_D H X par J j) := by
  intro i hi j hj hij
  rw [Finset.disjoint_left]
  intro y hyi hyj
  exact hij (a5_forest_kids_eq hpar (a5_forest_mem_kids.1 hi) (a5_forest_mem_kids.1 hj) hyi hyj)

lemma a5_forest_kids_noAdj [DecidableRel H.Adj] (hpar : IsBFSForest H X par) (J : Finset V)
    (w : V) :
    ∀ i ∈ a5_forest_kids par w, ∀ j ∈ a5_forest_kids par w, i ≠ j →
      ∀ x ∈ a5_forest_D H X par J i, ∀ y ∈ a5_forest_D H X par J j,
        ¬ (forestG H par).Adj x y := by
  intro i hi j hj hij x hx y hy hadj
  rcases hadj.2 with hxy | hyx
  · exact hij (a5_forest_kids_eq_of_par hpar (a5_forest_mem_kids.1 hi) (a5_forest_mem_kids.1 hj)
      hx hy hxy)
  · exact hij (a5_forest_kids_eq_of_par hpar (a5_forest_mem_kids.1 hj) (a5_forest_mem_kids.1 hi)
      hy hx hyx).symm

lemma a5_forest_D_delN [DecidableRel H.Adj] (hpar : IsBFSForest H X par) (J : Finset V) (w : V) :
    delN (forestG H par) (a5_forest_D H X par J w) w =
      (a5_forest_kids par w).biUnion (fun c => (a5_forest_D H X par J c).erase c) := by
  ext y
  have e1 : y ∈ delN (forestG H par) (a5_forest_D H X par J w) w ↔
      y ∈ (a5_forest_D H X par J w).erase w ∧ ¬ (forestG H par).Adj w y := by
    unfold delN
    rw [mem_filter]
  rw [e1, a5_forest_D_erase hpar, mem_biUnion, mem_biUnion]
  simp only [mem_erase, a5_forest_mem_kids]
  constructor
  · rintro ⟨⟨c, hc, hyD⟩, hadj⟩
    refine ⟨c, hc, fun hyc => hadj ?_, hyD⟩
    subst hyc
    exact ⟨(a5_forest_par_some hpar hc).1.symm, Or.inr hc⟩
  · rintro ⟨c, hc, hyc, hyD⟩
    refine ⟨⟨c, hc, hyD⟩, ?_⟩
    rintro ⟨-, hwy | hyw⟩
    · have h1 := (a5_forest_par_some hpar hwy).2
      have h2 := a5_forest_Dsc_depth (a5_forest_mem_D.1 hyD).2
      have h3 := (a5_forest_par_some hpar hc).2
      omega
    · have := a5_forest_Dsc_unique (a5_forest_mem_D.1 hyD).2 (a5_forest_Dsc_refl y) (by
        have h1 := (a5_forest_par_some hpar hyw).2
        have h3 := (a5_forest_par_some hpar hc).2
        omega)
      exact hyc this.symm

/-- No forest edge leaves `D(c)` inside `T` (`D(c) ⊆ T ⊆ J`, the parent of `c` outside `T`). -/
lemma a5_forest_noAdj_out [DecidableRel H.Adj] (hpar : IsBFSForest H X par) {J T : Finset V}
    {c : V} (hT : T ⊆ J) (hpc : ∀ z, par c = some z → z ∉ T) :
    ∀ y ∈ a5_forest_D H X par J c, ∀ z ∈ T, z ∉ a5_forest_D H X par J c →
      ¬ (forestG H par).Adj y z := by
  intro y hy z hzT hzD hadj
  rcases hadj.2 with hyz | hzy
  · by_cases hyc : y = c
    · subst hyc
      exact hpc z hyz hzT
    · exact hzD (a5_forest_mem_D.2 ⟨hT hzT, a5_forest_Dsc_par hpar hyz (a5_forest_mem_D.1 hy).2 hyc⟩)
  · exact hzD (a5_forest_mem_D.2 ⟨hT hzT, a5_forest_Dsc_down hpar hzy (a5_forest_mem_D.1 hy).2⟩)

end a5_forest_geo

/-! ## 4. The tree recursion of the forest law on `J` -/

section a5_forest_tree

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {X : Finset V} {par : V → Option V}

/-- `a(w)`: the occupancy of `w` in its subtree `D(w)` (the forward cavity probability). -/
def a5_forest_a (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V) (par : V → Option V)
    (act : V → ℝ) (J : Finset V) (w : V) : ℝ :=
  hcOcc (forestG H par) act (a5_forest_D H X par J w) w

/-- **The tree recursion** `a(w) = λ_w / (∏_c (1 − a(c))⁻¹ + λ_w)` at `w ∈ J`. -/
lemma a5_forest_a_rec (hpar : IsBFSForest H X par) {act : V → ℝ} (hact : ∀ v, 0 ≤ act v)
    {lam : ℝ} (hlam : ∀ v, act v ≤ lam) {J : Finset V} {w : V} (hw : w ∈ J) :
    a5_forest_a H X par act J w =
      act w / ((∏ c ∈ a5_forest_kids par w, (1 - a5_forest_a H X par act J c)⁻¹) + act w) := by
  have hwD : w ∈ a5_forest_D H X par J w := a5_forest_mem_D.2 ⟨hw, a5_forest_Dsc_refl w⟩
  have hZe : Zw (forestG H par) act ((a5_forest_D H X par J w).erase w) =
      ∏ c ∈ a5_forest_kids par w, Zw (forestG H par) act (a5_forest_D H X par J c) := by
    rw [a5_forest_D_erase hpar]
    exact a5_forest_Zw_biUnion act _ _ (a5_forest_kids_disj hpar J w)
      (a5_forest_kids_noAdj hpar J w)
  have hZn : Zw (forestG H par) act (delN (forestG H par) (a5_forest_D H X par J w) w) =
      ∏ c ∈ a5_forest_kids par w, (Zw (forestG H par) act (a5_forest_D H X par J c) *
        (1 - a5_forest_a H X par act J c)) := by
    rw [a5_forest_D_delN hpar]
    rw [a5_forest_Zw_biUnion act _ _ (fun i hi j hj hij => disjoint_of_subset_left (erase_subset _ _)
      (disjoint_of_subset_right (erase_subset _ _) (a5_forest_kids_disj hpar J w i hi j hj hij)))
      (fun i hi j hj hij x hx y hy => a5_forest_kids_noAdj hpar J w i hi j hj hij x
        (mem_of_mem_erase hx) y (mem_of_mem_erase hy))]
    exact prod_congr rfl fun c _ => a5_forest_Zw_erase_eq hact _ _
  have hL : a5_forest_a H X par act J w = act w *
      Zw (forestG H par) act (delN (forestG H par) (a5_forest_D H X par J w) w) /
        Zw (forestG H par) act (a5_forest_D H X par J w) := hcOcc_eq hact hwD
  rw [hL, Zw_delete act hwD, hZe, hZn, prod_mul_distrib, prod_inv_distrib]
  set Q := ∏ c ∈ a5_forest_kids par w, Zw (forestG H par) act (a5_forest_D H X par J c)
  set P := ∏ c ∈ a5_forest_kids par w, (1 - a5_forest_a H X par act J c)
  have hQ : 0 < Q := prod_pos fun c _ => Zw_pos hact _
  have hP : 0 < P := prod_pos fun c _ => by
    have := a5_forest_hcOcc_lt_one (G := forestG H par) hact hlam (a5_forest_D H X par J c) c
    unfold a5_forest_a
    linarith
  have hw0 := hact w
  have h1 : 0 < Q + act w * (Q * P) := by
    have := mul_nonneg hw0 (mul_pos hQ hP).le
    linarith
  have h2 : 0 < P⁻¹ + act w := by
    have := inv_pos.2 hP
    linarith
  rw [div_eq_div_iff h1.ne' h2.ne']
  field_simp

/-- **Child occupancy** `p(c) = a(c)(1 − p(w))` for a child `c` of `w` ("the occupancy of a child
with its parent vacant is its forward cavity probability `a`"). -/
lemma a5_forest_p_child (hpar : IsBFSForest H X par) {act : V → ℝ} (hact : ∀ v, 0 ≤ act v)
    {J : Finset V} {c w : V} (hc : par c = some w) :
    hcOcc (forestG H par) act J c =
      a5_forest_a H X par act J c * (1 - hcOcc (forestG H par) act J w) := by
  unfold a5_forest_a
  by_cases hcJ : c ∈ J
  swap
  · rw [hcOcc_of_notMem _ hcJ, hcOcc_of_notMem _ (fun h => hcJ (a5_forest_mem_D.1 h).1),
      zero_mul]
  have hcD : c ∈ a5_forest_D H X par J c := a5_forest_mem_D.2 ⟨hcJ, a5_forest_Dsc_refl c⟩
  have hcw := a5_forest_par_some hpar hc
  have hwD : w ∉ a5_forest_D H X par J c := fun h => by
    have := a5_forest_Dsc_depth (a5_forest_mem_D.1 h).2
    omega
  have hDsub : a5_forest_D H X par J c ⊆ J.erase w := fun y hy =>
    mem_erase.2 ⟨fun hyw => hwD (hyw ▸ hy), (a5_forest_mem_D.1 hy).1⟩
  have hloc : hcOcc (forestG H par) act (J.erase w) c =
      hcOcc (forestG H par) act (a5_forest_D H X par J c) c :=
    a5_forest_hcOcc_local hact hDsub hcD (a5_forest_noAdj_out hpar (erase_subset _ _)
      (fun z hz => by
        rw [hc, Option.some.injEq] at hz
        subst hz
        exact notMem_erase _ _))
  rw [← hloc]
  by_cases hwJ : w ∈ J
  · have hadj : (forestG H par).Adj c w := ⟨hcw.1, Or.inl hc⟩
    have hcw' : c ≠ w := fun h => by rw [h] at hcw; omega
    have hdel : delN (forestG H par) J c = delN (forestG H par) (J.erase w) c := by
      ext y
      simp only [delN, mem_filter, mem_erase]
      constructor
      · rintro ⟨⟨hyc, hy⟩, hn⟩
        exact ⟨⟨hyc, fun hyw => hn (hyw ▸ hadj), hy⟩, hn⟩
      · rintro ⟨⟨hyc, -, hy⟩, hn⟩
        exact ⟨⟨hyc, hy⟩, hn⟩
    rw [hcOcc_eq hact hcJ, hcOcc_eq hact (mem_erase.2 ⟨hcw', hcJ⟩),
      a5_forest_one_sub_hcOcc hact hwJ, hdel]
    have h1 := (Zw_pos (G := forestG H par) hact J).ne'
    have h2 := (Zw_pos (G := forestG H par) hact (J.erase w)).ne'
    field_simp
  · rw [erase_eq_of_notMem hwJ, hcOcc_of_notMem _ hwJ, sub_zero, mul_one]

/-- At a vertex without parent `p = a`. -/
lemma a5_forest_p_root (hpar : IsBFSForest H X par) {act : V → ℝ} (hact : ∀ v, 0 ≤ act v)
    {J : Finset V} {c : V} (hc : par c = none) :
    hcOcc (forestG H par) act J c = a5_forest_a H X par act J c := by
  unfold a5_forest_a
  by_cases hcJ : c ∈ J
  · have hcD : c ∈ a5_forest_D H X par J c := a5_forest_mem_D.2 ⟨hcJ, a5_forest_Dsc_refl c⟩
    exact a5_forest_hcOcc_local hact (a5_forest_D_sub J c) hcD
      (a5_forest_noAdj_out hpar (subset_refl J) (fun z hz => by rw [hc] at hz; cases hz))
  · rw [hcOcc_of_notMem _ hcJ, hcOcc_of_notMem _ (fun h => hcJ (a5_forest_mem_D.1 h).1)]

/-- `p ≤ a` everywhere. -/
lemma a5_forest_p_le_a (hpar : IsBFSForest H X par) {act : V → ℝ} (hact : ∀ v, 0 ≤ act v)
    {J : Finset V} (c : V) :
    hcOcc (forestG H par) act J c ≤ a5_forest_a H X par act J c := by
  cases hc : par c with
  | none => exact (a5_forest_p_root hpar hact hc).le
  | some w =>
    rw [a5_forest_p_child hpar hact hc]
    have h0 : 0 ≤ a5_forest_a H X par act J c := a5_forest_hcOcc_nonneg hact _ _
    have h1 : 0 ≤ hcOcc (forestG H par) act J w := a5_forest_hcOcc_nonneg hact _ _
    nlinarith

lemma a5_forest_a_nonneg {act : V → ℝ} (hact : ∀ v, 0 ≤ act v) (J : Finset V) (w : V) :
    0 ≤ a5_forest_a H X par act J w := a5_forest_hcOcc_nonneg hact _ _

lemma a5_forest_a_lt_one {act : V → ℝ} (hact : ∀ v, 0 ≤ act v) {lam : ℝ}
    (hlam : ∀ v, act v ≤ lam) (J : Finset V) (w : V) : a5_forest_a H X par act J w < 1 :=
  a5_forest_hcOcc_lt_one hact hlam _ _

/-- **(C5) at a vertex with a parent:** `d · a(w) Σ_c a(c) ≤ 1`. -/
lemma a5_forest_ang {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, H.degree v ≤ d + 1)
    (hpar : IsBFSForest H X par) {act : V → ℝ} (hact : ∀ v, 0 ≤ act v ∧ act v ≤ lamc d)
    (J : Finset V) {w y : V} (hw : par w = some y) :
    (d : ℝ) * (a5_forest_a H X par act J w *
      ∑ c ∈ a5_forest_kids par w, a5_forest_a H X par act J c) ≤ 1 := by
  have hact0 : ∀ v, 0 ≤ act v := fun v => (hact v).1
  have hlam : ∀ v, act v ≤ lamc d := fun v => (hact v).2
  by_cases hwJ : w ∈ J
  · rw [a5_forest_a_rec hpar hact0 hlam hwJ, ← mul_assoc]
    exact a5_forest_ang_pad hd _ (a5_forest_kids_card_of_par hdeg hpar hw) _
      (fun c _ => a5_forest_a_nonneg hact0 J c) (fun c _ => a5_forest_a_lt_one hact0 hlam J c)
      (hact0 w) (hlam w)
  · have : a5_forest_a H X par act J w = 0 :=
      hcOcc_of_notMem _ (fun h => hwJ (a5_forest_mem_D.1 h).1)
    rw [this, zero_mul, mul_zero]
    exact zero_le_one

/-- At any vertex (at most `d + 1` children): `a(w) Σ_c a(c) ≤ d + 1`. -/
lemma a5_forest_ang_root {d : ℕ} (hdeg : ∀ v, H.degree v ≤ d + 1)
    (hpar : IsBFSForest H X par) {act : V → ℝ} (hact0 : ∀ v, 0 ≤ act v) {lam : ℝ}
    (hlam : ∀ v, act v ≤ lam) (J : Finset V) (w : V) :
    a5_forest_a H X par act J w * ∑ c ∈ a5_forest_kids par w, a5_forest_a H X par act J c ≤
      (d : ℝ) + 1 := by
  have h1 : ∑ c ∈ a5_forest_kids par w, a5_forest_a H X par act J c ≤
      ∑ _c ∈ a5_forest_kids par w, (1 : ℝ) :=
    sum_le_sum fun c _ => (a5_forest_a_lt_one hact0 hlam J c).le
  rw [sum_const, nsmul_eq_mul, mul_one] at h1
  have h2 : ((a5_forest_kids par w).card : ℝ) ≤ (d : ℝ) + 1 := by
    exact_mod_cast a5_forest_kids_card hdeg hpar w
  have h3 := a5_forest_a_nonneg (H := H) (X := X) (par := par) hact0 J w
  have h4 := (a5_forest_a_lt_one (H := H) (X := X) (par := par) hact0 hlam J w).le
  have h5 : 0 ≤ ∑ c ∈ a5_forest_kids par w, a5_forest_a H X par act J c :=
    sum_nonneg fun c _ => a5_forest_a_nonneg hact0 J c
  calc a5_forest_a H X par act J w * ∑ c ∈ a5_forest_kids par w, a5_forest_a H X par act J c
      ≤ 1 * ∑ c ∈ a5_forest_kids par w, a5_forest_a H X par act J c :=
        mul_le_mul_of_nonneg_right h4 h5
    _ ≤ (d : ℝ) + 1 := by linarith

end a5_forest_tree

/-! ## 5. Summed products of `a_parent a_child` -/

section a5_forest_sum

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} {X : Finset V}
  {par : V → Option V}

open Classical in
/-- The descendants of `w` at offset `s` (the index set of `descSq`). -/
def a5_forest_dset (H : SimpleGraph V) (X : Finset V) (par : V → Option V) (w : V) (s : ℕ) :
    Finset V :=
  univ.filter (fun x => depth H X x = depth H X w + s ∧ armAt H X par x s = w)

lemma a5_forest_mem_dset {w x : V} {s : ℕ} :
    x ∈ a5_forest_dset H X par w s ↔ depth H X x = depth H X w + s ∧ armAt H X par x s = w := by
  unfold a5_forest_dset
  simp only [mem_filter, mem_univ, true_and]

/-- `Σ_{x ∈ dset w s} ∏_{k<s} f(x_k, x_{k+1})` along the arm `x_k = armAt x k`. -/
def a5_forest_dW (H : SimpleGraph V) (X : Finset V) (par : V → Option V) (f : V → V → ℝ) (w : V)
    (s : ℕ) : ℝ :=
  ∑ x ∈ a5_forest_dset H X par w s,
    ∏ k ∈ range s, f (armAt H X par x k) (armAt H X par x (k + 1))

lemma a5_forest_dset_zero (w : V) : a5_forest_dset H X par w 0 ⊆ {w} := by
  intro x hx
  rw [a5_forest_mem_dset, a5_forest_armAt_zero] at hx
  exact mem_singleton.2 hx.2

lemma a5_forest_dW_zero (f : V → V → ℝ) (w : V) : a5_forest_dW H X par f w 0 ≤ 1 := by
  unfold a5_forest_dW
  simp only [range_zero, prod_empty, sum_const, nsmul_eq_mul, mul_one]
  have := card_le_card (a5_forest_dset_zero (H := H) (X := X) (par := par) w)
  rw [card_singleton] at this
  exact_mod_cast this

/-- The descendants at offset `s + 1` are the descendants at offset `s` of the children. -/
lemma a5_forest_dset_succ (hpar : IsBFSForest H X par) (w : V) (s : ℕ) :
    a5_forest_dset H X par w (s + 1) =
      (a5_forest_kids par w).biUnion (fun c => a5_forest_dset H X par c s) := by
  ext x
  rw [mem_biUnion]
  simp only [a5_forest_mem_dset, a5_forest_mem_kids]
  constructor
  · rintro ⟨hdep, harm⟩
    have hr : Rooted H X x := by
      by_contra hn
      rw [a5_forest_depth_unrooted hn] at hdep
      omega
    obtain ⟨hwr, hwd⟩ := a5_forest_iter hpar hr s (by omega)
    have hnot : (fun y => (par y).getD y)^[s] x ∉ X := fun h => by
      rw [a5_forest_depth_of_mem h] at hwd; omega
    obtain ⟨y, hy, -, -⟩ := (hpar ((fun y => (par y).getD y)^[s] x)).1 ⟨hwr, hnot⟩
    have hyw : y = w := by
      rw [a5_forest_armAt_eq H X par x (s + 1) (by omega), Function.iterate_succ_apply', hy] at harm
      exact harm
    subst hyw
    refine ⟨_, hy, ?_, a5_forest_armAt_eq H X par x s (by omega)⟩
    have := (a5_forest_par_some hpar hy).2
    omega
  · rintro ⟨c, hc, hdep, harm⟩
    have hcw := (a5_forest_par_some hpar hc).2
    refine ⟨by omega, ?_⟩
    rw [a5_forest_armAt_eq H X par x (s + 1) (by omega), Function.iterate_succ_apply',
      ← a5_forest_armAt_eq H X par x s (by omega), harm]
    simp [hc]

lemma a5_forest_dW_succ (hpar : IsBFSForest H X par) (f : V → V → ℝ) (w : V) (s : ℕ) :
    a5_forest_dW H X par f w (s + 1) =
      ∑ c ∈ a5_forest_kids par w, f c w * a5_forest_dW H X par f c s := by
  unfold a5_forest_dW
  rw [a5_forest_dset_succ hpar, sum_biUnion]
  · refine sum_congr rfl fun c hc => ?_
    rw [mul_sum]
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨hdep, harm⟩ := a5_forest_mem_dset.1 hx
    have hcw := (a5_forest_par_some hpar (a5_forest_mem_kids.1 hc)).2
    have harm1 : armAt H X par x (s + 1) = w := by
      rw [a5_forest_armAt_eq H X par x (s + 1) (by omega), Function.iterate_succ_apply',
        ← a5_forest_armAt_eq H X par x s (by omega), harm]
      simp [a5_forest_mem_kids.1 hc]
    rw [prod_range_succ, harm, harm1]
    ring
  · intro c _ c' _ hcc'
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact hcc' ((a5_forest_mem_dset.1 hx).2.symm.trans (a5_forest_mem_dset.1 hx').2)

variable [DecidableRel H.Adj]

/-- Below a vertex with a parent: `Σ ∏ a_parent a_child ≤ d^{−s}`. -/
lemma a5_forest_dW_par {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, H.degree v ≤ d + 1)
    (hpar : IsBFSForest H X par) {act : V → ℝ} (hact : ∀ v, 0 ≤ act v ∧ act v ≤ lamc d)
    (J : Finset V) :
    ∀ (s : ℕ) (w y : V), par w = some y →
      a5_forest_dW H X par (fun y z => a5_forest_a H X par act J y * a5_forest_a H X par act J z)
        w s ≤ ((d : ℝ)⁻¹) ^ s
  | 0, w, _, _ => by simpa using a5_forest_dW_zero (H := H) (X := X) (par := par) _ w
  | s + 1, w, y, hw => by
    have hact0 : ∀ v, 0 ≤ act v := fun v => (hact v).1
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    rw [a5_forest_dW_succ hpar]
    have hstep : ∀ c ∈ a5_forest_kids par w,
        (a5_forest_a H X par act J c * a5_forest_a H X par act J w) *
          a5_forest_dW H X par
            (fun y z => a5_forest_a H X par act J y * a5_forest_a H X par act J z) c s ≤
        (a5_forest_a H X par act J c * a5_forest_a H X par act J w) * ((d : ℝ)⁻¹) ^ s :=
      fun c hc => mul_le_mul_of_nonneg_left
        (a5_forest_dW_par hd hdeg hpar hact J s c w (a5_forest_mem_kids.1 hc))
        (mul_nonneg (a5_forest_a_nonneg hact0 J c) (a5_forest_a_nonneg hact0 J w))
    refine (sum_le_sum hstep).trans ?_
    have hang := a5_forest_ang hd hdeg hpar hact J hw
    have hM : ∑ c ∈ a5_forest_kids par w,
        a5_forest_a H X par act J c * a5_forest_a H X par act J w ≤ (d : ℝ)⁻¹ := by
      rw [← sum_mul, mul_comm, inv_eq_one_div, le_div_iff₀ hd0]
      linarith
    calc ∑ c ∈ a5_forest_kids par w,
          (a5_forest_a H X par act J c * a5_forest_a H X par act J w) * ((d : ℝ)⁻¹) ^ s
        = (∑ c ∈ a5_forest_kids par w,
            a5_forest_a H X par act J c * a5_forest_a H X par act J w) * ((d : ℝ)⁻¹) ^ s := by
          rw [sum_mul]
      _ ≤ (d : ℝ)⁻¹ * ((d : ℝ)⁻¹) ^ s := mul_le_mul_of_nonneg_right hM (by positivity)
      _ = ((d : ℝ)⁻¹) ^ (s + 1) := by rw [pow_succ]; ring

/-- At any vertex: `Σ ∏ a_parent a_child ≤ d(d+1) d^{−s}` (the root has at most `d+1` children). -/
lemma a5_forest_dW_all {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, H.degree v ≤ d + 1)
    (hpar : IsBFSForest H X par) {act : V → ℝ} (hact : ∀ v, 0 ≤ act v ∧ act v ≤ lamc d)
    (J : Finset V) (w : V) (s : ℕ) :
    a5_forest_dW H X par (fun y z => a5_forest_a H X par act J y * a5_forest_a H X par act J z)
      w s ≤ (d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ)⁻¹) ^ s := by
  have hact0 : ∀ v, 0 ≤ act v := fun v => (hact v).1
  have hlam : ∀ v, act v ≤ lamc d := fun v => (hact v).2
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  cases s with
  | zero =>
    have h0 := a5_forest_dW_zero (H := H) (X := X) (par := par)
      (fun y z => a5_forest_a H X par act J y * a5_forest_a H X par act J z) w
    have hd1 : (1 : ℝ) ≤ (d : ℝ) * ((d : ℝ) + 1) := by nlinarith
    rw [pow_zero, mul_one]
    exact h0.trans hd1
  | succ s =>
    rw [a5_forest_dW_succ hpar]
    have hstep : ∀ c ∈ a5_forest_kids par w,
        (a5_forest_a H X par act J c * a5_forest_a H X par act J w) *
          a5_forest_dW H X par
            (fun y z => a5_forest_a H X par act J y * a5_forest_a H X par act J z) c s ≤
        (a5_forest_a H X par act J c * a5_forest_a H X par act J w) * ((d : ℝ)⁻¹) ^ s :=
      fun c hc => mul_le_mul_of_nonneg_left
        (a5_forest_dW_par hd hdeg hpar hact J s c w (a5_forest_mem_kids.1 hc))
        (mul_nonneg (a5_forest_a_nonneg hact0 J c) (a5_forest_a_nonneg hact0 J w))
    refine (sum_le_sum hstep).trans ?_
    have hM : ∑ c ∈ a5_forest_kids par w,
        a5_forest_a H X par act J c * a5_forest_a H X par act J w ≤ (d : ℝ) + 1 := by
      rw [← sum_mul, mul_comm]
      exact a5_forest_ang_root hdeg hpar hact0 hlam J w
    calc ∑ c ∈ a5_forest_kids par w,
          (a5_forest_a H X par act J c * a5_forest_a H X par act J w) * ((d : ℝ)⁻¹) ^ s
        = (∑ c ∈ a5_forest_kids par w,
            a5_forest_a H X par act J c * a5_forest_a H X par act J w) * ((d : ℝ)⁻¹) ^ s := by
          rw [sum_mul]
      _ ≤ ((d : ℝ) + 1) * ((d : ℝ)⁻¹) ^ s := mul_le_mul_of_nonneg_right hM (by positivity)
      _ = (d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ)⁻¹) ^ (s + 1) := by
          rw [pow_succ]
          field_simp

end a5_forest_sum

/-! ## 6. The telescoping along one arm -/

/-- **The telescoping** (arms.md:100 "On each path the product of `k`'s equals the product of the
child `a`'s times the square root of the ratio of the spin variances at the start and finish. …
The product of child `a`'s is itself comparable to the product of the angular derivatives
`√(a_parent a_child)`, by telescoping"), as an inequality on sequences: `q k = p(y_k)`,
`α k = a(y_k)`, `q k = α k (1 − q (k+1))` below the top, `q s ≤ α s`, `1 − q ≥ 1/(1+λ)`. -/
lemma a5_forest_alg (s : ℕ) (hs : 0 < s) (q α : ℕ → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (hq : ∀ k ≤ s, 0 < q k ∧ q k < 1) (hchild : ∀ k < s, q k = α k * (1 - q (k + 1)))
    (hqa : q s ≤ α s) (hα : ∀ k ≤ s, 0 ≤ α k) (h1q : ∀ k ≤ s, 1 / (1 + lam) ≤ 1 - q k) :
    (∏ k ∈ range s, Real.sqrt (q k * q (k + 1) / ((1 - q k) * (1 - q (k + 1))))) ^ 2 ≤
      (1 + lam) ^ 2 * ∏ k ∈ range s, (α k * α (k + 1)) := by
  rw [a6_prod s q hq]
  have hratio : ∏ k ∈ range s, q k / (1 - q (k + 1)) = ∏ k ∈ range s, α k := by
    refine prod_congr rfl fun k hk => ?_
    have hk' := mem_range.1 hk
    have h1 : 0 < 1 - q (k + 1) := by linarith [(hq (k + 1) (by omega)).2]
    rw [hchild k hk', mul_div_assoc, div_self h1.ne', mul_one]
  have hq0 := hq 0 (Nat.zero_le _)
  have hqs := hq s le_rfl
  have hV0pos : 0 < varB (q 0) := by unfold varB; exact mul_pos hq0.1 (by linarith)
  have hVs0 : 0 ≤ varB (q s) := by unfold varB; exact mul_nonneg hqs.1.le (by linarith)
  have hVs : varB (q s) ≤ α s := by
    unfold varB
    have : q s * (1 - q s) ≤ q s := by nlinarith
    linarith
  have hV0 : varB (q 0) = α 0 * (1 - q 1) * (1 - q 0) := by
    have h := hchild 0 hs
    unfold varB
    rw [← h]
  have hPi : 0 ≤ ∏ k ∈ range s, (α k * α (k + 1)) := prod_nonneg fun k hk => by
    have := mem_range.1 hk
    exact mul_nonneg (hα k (by omega)) (hα (k + 1) (by omega))
  have hAPi : (∏ k ∈ range s, α k) ^ 2 * α s = α 0 * ∏ k ∈ range s, (α k * α (k + 1)) := by
    rw [prod_mul_distrib, sq]
    have h1 : α 0 * ∏ k ∈ range s, α (k + 1) = (∏ k ∈ range s, α k) * α s := by
      rw [← prod_range_succ, prod_range_succ']
      ring
    calc (∏ k ∈ range s, α k) * (∏ k ∈ range s, α k) * α s
        = (∏ k ∈ range s, α k) * ((∏ k ∈ range s, α k) * α s) := by ring
      _ = (∏ k ∈ range s, α k) * (α 0 * ∏ k ∈ range s, α (k + 1)) := by rw [h1]
      _ = α 0 * ((∏ k ∈ range s, α k) * ∏ k ∈ range s, α (k + 1)) := by ring
  have hone : 1 ≤ (1 + lam) ^ 2 * ((1 - q 1) * (1 - q 0)) := by
    have hl1 : 0 < 1 + lam := by linarith
    have e1 : 1 ≤ (1 + lam) * (1 - q 1) := by
      have := h1q 1 hs
      rwa [div_le_iff₀ hl1, mul_comm] at this
    have e0 : 1 ≤ (1 + lam) * (1 - q 0) := by
      have := h1q 0 (Nat.zero_le _)
      rwa [div_le_iff₀ hl1, mul_comm] at this
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ ((1 + lam) * (1 - q 1)) * ((1 + lam) * (1 - q 0)) :=
          mul_le_mul e1 e0 zero_le_one (by linarith)
      _ = (1 + lam) ^ 2 * ((1 - q 1) * (1 - q 0)) := by ring
  rw [hratio, mul_pow, Real.sq_sqrt (div_nonneg hVs0 hV0pos.le), div_mul_eq_mul_div,
    div_le_iff₀ hV0pos, hV0]
  generalize hA : ∏ k ∈ range s, α k = A at hAPi ⊢
  generalize hPdef : ∏ k ∈ range s, (α k * α (k + 1)) = Pi at hAPi hPi ⊢
  calc varB (q s) * A ^ 2 ≤ α s * A ^ 2 := mul_le_mul_of_nonneg_right hVs (sq_nonneg _)
    _ = α 0 * Pi := by rw [mul_comm, hAPi]
    _ = α 0 * Pi * 1 := by ring
    _ ≤ α 0 * Pi * ((1 + lam) ^ 2 * ((1 - q 1) * (1 - q 0))) :=
        mul_le_mul_of_nonneg_left hone (mul_nonneg (hα 0 (Nat.zero_le _)) hPi)
    _ = (1 + lam) ^ 2 * Pi * (α 0 * (1 - q 1) * (1 - q 0)) := by ring

section a5_forest_point

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {X : Finset V} {par : V → Option V}

/-- The arm of a descendant: consecutive parents, and a common tree root. -/
lemma a5_forest_path (hpar : IsBFSForest H X par) {v x : V} {s : ℕ}
    (hx : x ∈ a5_forest_dset H X par v s) :
    (∀ k < s, par (armAt H X par x k) = some (armAt H X par x (k + 1))) ∧
      (∀ k ≤ s, treeRoot H X par (armAt H X par x k) = treeRoot H X par v) := by
  obtain ⟨hdep, harm⟩ := a5_forest_mem_dset.1 hx
  rcases Nat.eq_zero_or_pos s with hs | hs
  · subst hs
    refine ⟨fun k hk => absurd hk (Nat.not_lt_zero k), fun k hk => ?_⟩
    have : k = 0 := Nat.le_zero.1 hk
    subst this
    rw [harm]
  · have hr : Rooted H X x := by
      by_contra hn
      rw [a5_forest_depth_unrooted hn] at hdep
      omega
    have htr : ∀ k ≤ s, treeRoot H X par (armAt H X par x k) = treeRoot H X par x := by
      intro k hk
      obtain ⟨-, hkd⟩ := a5_forest_iter hpar hr k (by omega)
      rw [a5_forest_armAt_eq H X par x k (by omega)]
      unfold treeRoot
      rw [← Function.iterate_add_apply, hkd]
    refine ⟨fun k hk => ?_, fun k hk => by rw [htr k hk, ← harm, htr s le_rfl]⟩
    obtain ⟨hkr, hkd⟩ := a5_forest_iter hpar hr k (by omega)
    have hnot : (fun y => (par y).getD y)^[k] x ∉ X := fun h => by
      rw [a5_forest_depth_of_mem h] at hkd; omega
    obtain ⟨y, hy, -, -⟩ := (hpar _).1 ⟨hkr, hnot⟩
    rw [a5_forest_armAt_eq H X par x k (by omega), a5_forest_armAt_eq H X par x (k + 1) (by omega),
      Function.iterate_succ_apply', hy]
    rfl

/-- **Pointwise bound** for one descendant `x` at offset `s` below `v`:
`(∏ k)² ≤ (1+λ_c)² ∏ a_parent a_child`. -/
lemma a5_forest_point {d : ℕ} (hd : 2 ≤ d) (hpar : IsBFSForest H X par) {act : V → ℝ}
    (hact : ∀ v, 0 ≤ act v ∧ act v ≤ lamc d) {lmin : ℝ} (hlmin : 0 < lmin) {J : Finset V}
    {v : V} (hJ : ∀ x ∈ J, treeRoot H X par x = treeRoot H X par v → lmin ≤ act x) {s : ℕ}
    {x : V} (hx : x ∈ a5_forest_dset H X par v s) :
    (∏ k ∈ range s, kEdge (hcOcc (forestG H par) act J) (armAt H X par x k)
        (armAt H X par x (k + 1))) ^ 2 ≤
      (1 + lamc d) ^ 2 * ∏ k ∈ range s, (a5_forest_a H X par act J (armAt H X par x k) *
        a5_forest_a H X par act J (armAt H X par x (k + 1))) := by
  have hact0 : ∀ v, 0 ≤ act v := fun v => (hact v).1
  have hlam : ∀ v, act v ≤ lamc d := fun v => (hact v).2
  have hlc : 0 < lamc d := lamc_pos hd
  obtain ⟨hparP, hroot⟩ := a5_forest_path hpar hx
  have harm := (a5_forest_mem_dset.1 hx).2
  have hPi : 0 ≤ ∏ k ∈ range s, (a5_forest_a H X par act J (armAt H X par x k) *
      a5_forest_a H X par act J (armAt H X par x (k + 1))) :=
    prod_nonneg fun k _ => mul_nonneg (a5_forest_a_nonneg hact0 J _) (a5_forest_a_nonneg hact0 J _)
  rcases Nat.eq_zero_or_pos s with hs | hs
  · subst hs
    simp only [range_zero, prod_empty, one_pow, mul_one]
    nlinarith
  by_cases hall : ∀ k ≤ s, armAt H X par x k ∈ J
  · have hqpos : ∀ k ≤ s, 0 < hcOcc (forestG H par) act J (armAt H X par x k) ∧
        hcOcc (forestG H par) act J (armAt H X par x k) < 1 := fun k hk =>
      ⟨a5_forest_hcOcc_pos hact0 (hall k hk)
        (lt_of_lt_of_le hlmin (hJ _ (hall k hk) (hroot k hk))),
       a5_forest_hcOcc_lt_one hact0 hlam J _⟩
    have hqa : hcOcc (forestG H par) act J (armAt H X par x s) ≤
        a5_forest_a H X par act J (armAt H X par x s) := a5_forest_p_le_a hpar hact0 _
    exact a5_forest_alg s hs (fun k => hcOcc (forestG H par) act J (armAt H X par x k))
      (fun k => a5_forest_a H X par act J (armAt H X par x k)) hlc.le hqpos
      (fun k hk => a5_forest_p_child hpar hact0 (hparP k hk)) hqa
      (fun k _ => a5_forest_a_nonneg hact0 J _)
      (fun k _ => a5_forest_one_sub_ge hact0 hlam J _)
  · push Not at hall
    obtain ⟨j, hj, hjJ⟩ := hall
    have hpj : hcOcc (forestG H par) act J (armAt H X par x j) = 0 := hcOcc_of_notMem _ hjJ
    have hzero : ∏ k ∈ range s, kEdge (hcOcc (forestG H par) act J) (armAt H X par x k)
        (armAt H X par x (k + 1)) = 0 := by
      rcases lt_or_eq_of_le hj with hjs | hjs
      · apply prod_eq_zero (mem_range.2 hjs)
        unfold kEdge
        rw [hpj, zero_mul, zero_div, Real.sqrt_zero]
      · apply prod_eq_zero (mem_range.2 (show s - 1 < s by omega))
        unfold kEdge
        rw [show s - 1 + 1 = j by omega, hpj, mul_zero, zero_div, Real.sqrt_zero]
    rw [hzero, zero_pow two_ne_zero]
    exact mul_nonneg (sq_nonneg _) hPi

end a5_forest_point

/-! ## 7. The node -/

/-- **[A5-FOREST] proved** (the frozen type `A5ForestStmt d`; arms.md:100 "Thus the summed squares
cost at most `C d^{−s}` by (C5)"), with `C = (1+λ_c)² d (d+1)`. -/
theorem a5_forest_proof {d : ℕ} (hd : 2 ≤ d) : A5ForestStmt d := by
  intro lmin hlmin
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  refine ⟨(1 + lamc d) ^ 2 * ((d : ℝ) * ((d : ℝ) + 1)), by positivity, ?_⟩
  intro V _ _ H _ X par hdeg hpar act hact J v _ hJ s
  have hdesc : descSq H X par (hcOcc (forestG H par) act J) v s =
      ∑ x ∈ a5_forest_dset H X par v s,
        (∏ k ∈ range s, kEdge (hcOcc (forestG H par) act J) (armAt H X par x k)
          (armAt H X par x (k + 1))) ^ 2 := by
    unfold descSq
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext x
    rw [a5_forest_mem_dset]
    simp only [mem_filter, mem_univ, true_and]
  rw [hdesc]
  calc ∑ x ∈ a5_forest_dset H X par v s,
        (∏ k ∈ range s, kEdge (hcOcc (forestG H par) act J) (armAt H X par x k)
          (armAt H X par x (k + 1))) ^ 2
      ≤ ∑ x ∈ a5_forest_dset H X par v s, (1 + lamc d) ^ 2 *
          ∏ k ∈ range s, (a5_forest_a H X par act J (armAt H X par x k) *
            a5_forest_a H X par act J (armAt H X par x (k + 1))) :=
        sum_le_sum fun x hx => a5_forest_point hd hpar hact hlmin hJ hx
    _ = (1 + lamc d) ^ 2 * a5_forest_dW H X par
          (fun y z => a5_forest_a H X par act J y * a5_forest_a H X par act J z) v s := by
        unfold a5_forest_dW
        rw [mul_sum]
    _ ≤ (1 + lamc d) ^ 2 * ((d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ)⁻¹) ^ s) :=
        mul_le_mul_of_nonneg_left (a5_forest_dW_all hd hdeg hpar hact J v s) (sq_nonneg _)
    _ = (1 + lamc d) ^ 2 * ((d : ℝ) * ((d : ℝ) + 1)) * ((d : ℝ)⁻¹) ^ s := by ring

/-- **[A5-FOREST] `a5_forest`** (arms.md:100 "Thus the summed squares cost at most `Cd^{−s}` by
(C5)"): the plan signature (`PlanSigs.lean`), no `may_assume`. -/
theorem a5_forest {d : ℕ} (hd : 2 ≤ d) :
    A5ForestStmt d := a5_forest_proof hd

end N
end SCArms
end CritFPTAS
