import CritFPTAS.SCArmsDefsPlan

/-!
# SC-ARMS sub-node [GEO-DESC] `geo_desc`: proof (`N.geo_desc`, the frozen type `GeoDescStmt d`)

arms.md:46 "bounded by a constant by counting descendants"; arms.md:130 "Exceptional roots cost a
constant each by counting descendants". Frozen statement: `GeoDescStmt` (`SCArmsDefsPlan.lean:248`,
sha256 `805de1f548c528563601b50dfcefbfb7fa00340f3f1ee38b9d4ba15f554049f8`); template theorem
`geo_desc` (`SCArmsSubNodes.lean:33`).

**Proof.** In a breadth-first forest the descendants of `u` at offset `k + 1` are descendants at
offset `k` of the children of `u` (the vertices `c` with `par c = some u`). A child is a neighbour,
so `u` has at most `degree u ≤ d + 1` children, and a vertex that has a parent `y` has at most `d`
children (the parent is a neighbour that is not a child, by depth). Induction on `k` gives
`≤ d ^ k` descendants for a vertex with a parent and `≤ (d + 1) d ^ k` for any vertex.

No `may_assume`. Imports only the sorry-free `SCArmsDefsPlan`. Helpers are prefixed `geo_desc_`.
The depth/arm facts are adapted (restated on `iterate` and re-proved, about 25 lines) from
`SCForest.N.core_of_f10_aux.depth_of_mem`, `rooted_of_adj`, `arm_spec` (`SCForestCoreBase.lean`, an
upstream proof module that is not imported here, §4c).
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace CritFPTAS
namespace SCArms
namespace N

open Finset SimpleGraph SCForest

section geo_desc_helpers

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} {X : Finset V}
  {par : V → Option V}

lemma geo_desc_depth_of_mem {x : V} (hx : x ∈ X) : depth H X x = 0 :=
  Nat.le_zero.1 (Nat.sInf_le ⟨x, hx, Walk.nil, rfl⟩)

lemma geo_desc_rooted_of_adj {x y : V} (h : H.Adj x y) (hy : Rooted H X y) : Rooted H X x := by
  obtain ⟨i, hi, hr⟩ := hy
  exact ⟨i, hi, h.reachable.trans hr⟩

/-- A vertex with a parent: the parent is a neighbour one level closer to `X`. -/
lemma geo_desc_par_some (hpar : IsBFSForest H X par) {c u : V} (h : par c = some u) :
    H.Adj c u ∧ depth H X u + 1 = depth H X c := by
  by_cases hc : Rooted H X c ∧ c ∉ X
  · obtain ⟨y, hy, hadj, hd⟩ := (hpar c).1 hc
    rw [h, Option.some.injEq] at hy
    subst hy
    exact ⟨hadj, hd⟩
  · have : c ∈ X ∨ ¬ Rooted H X c := by tauto
    rw [(hpar c).2 this] at h
    exact absurd h (by simp)

/-- The arm `f^[k] x` of a rooted vertex stays rooted and climbs one level per step (adapted from
`SCForest.N.core_of_f10_aux.arm_spec`). -/
lemma geo_desc_iter (hpar : IsBFSForest H X par) {x : V} (hx : Rooted H X x) :
    ∀ k, k ≤ depth H X x →
      Rooted H X ((fun y => (par y).getD y)^[k] x) ∧
        depth H X ((fun y => (par y).getD y)^[k] x) + k = depth H X x
  | 0, _ => by simp [hx]
  | k + 1, hk => by
    obtain ⟨hr, hd⟩ := geo_desc_iter hpar hx k (by omega)
    have hnot : (fun y => (par y).getD y)^[k] x ∉ X := fun h => by
      rw [geo_desc_depth_of_mem h] at hd; omega
    obtain ⟨y, hy, hadj, hdy⟩ := (hpar _).1 ⟨hr, hnot⟩
    have hstep : (fun y => (par y).getD y)^[k + 1] x = y := by
      rw [Function.iterate_succ_apply', hy]; rfl
    rw [hstep]
    exact ⟨geo_desc_rooted_of_adj hadj.symm hr, by omega⟩

open Classical in
/-- The descendants of `u` at offset `k` (the set of `GeoDescStmt`). -/
noncomputable def geo_desc_set (H : SimpleGraph V) (X : Finset V) (par : V → Option V) (u : V)
    (k : ℕ) : Finset V :=
  univ.filter (fun x => Rooted H X x ∧ depth H X x = depth H X u + k ∧ armAt H X par x k = u)

open Classical in
/-- The children of `u` in the forest `par`. -/
noncomputable def geo_desc_kids (par : V → Option V) (u : V) : Finset V :=
  univ.filter (fun c => par c = some u)

lemma geo_desc_mem_set {u x : V} {k : ℕ} :
    x ∈ geo_desc_set H X par u k ↔
      Rooted H X x ∧ depth H X x = depth H X u + k ∧ armAt H X par x k = u := by
  classical
  unfold geo_desc_set
  simp only [mem_filter, mem_univ, true_and]

lemma geo_desc_mem_kids {u c : V} : c ∈ geo_desc_kids par u ↔ par c = some u := by
  classical
  unfold geo_desc_kids
  simp only [mem_filter, mem_univ, true_and]

lemma geo_desc_set_zero (u : V) : geo_desc_set H X par u 0 ⊆ {u} := by
  intro x hx
  obtain ⟨-, -, harm⟩ := geo_desc_mem_set.1 hx
  simp only [armAt, Nat.zero_min, Function.iterate_zero, id_eq] at harm
  exact mem_singleton.2 harm

/-- Descendants at offset `k + 1` are descendants at offset `k` of children. -/
lemma geo_desc_set_succ (hpar : IsBFSForest H X par) (u : V) (k : ℕ) :
    geo_desc_set H X par u (k + 1) ⊆
      (geo_desc_kids par u).biUnion (fun c => geo_desc_set H X par c k) := by
  intro x hx
  obtain ⟨hr, hdep, harm⟩ := geo_desc_mem_set.1 hx
  have hk1 : min (k + 1) (depth H X x) = k + 1 := Nat.min_eq_left (by omega)
  have hk0 : min k (depth H X x) = k := Nat.min_eq_left (by omega)
  obtain ⟨hwr, hwd⟩ := geo_desc_iter hpar hr k (by omega)
  have hnot : (fun y => (par y).getD y)^[k] x ∉ X := fun h => by
    rw [geo_desc_depth_of_mem h] at hwd; omega
  obtain ⟨y, hy, -, -⟩ := (hpar ((fun y => (par y).getD y)^[k] x)).1 ⟨hwr, hnot⟩
  have hyu : y = u := by
    have h := harm
    simp only [armAt, hk1] at h
    rw [Function.iterate_succ_apply', hy] at h
    exact h
  subst hyu
  refine mem_biUnion.2 ⟨_, geo_desc_mem_kids.2 hy, geo_desc_mem_set.2 ⟨hr, ?_, ?_⟩⟩
  · have := (geo_desc_par_some hpar hy).2
    omega
  · simp only [armAt, hk0]

lemma geo_desc_kids_sub (hpar : IsBFSForest H X par) [DecidableRel H.Adj] (u : V) :
    geo_desc_kids par u ⊆ H.neighborFinset u := by
  intro c hc
  rw [mem_neighborFinset]
  exact (geo_desc_par_some hpar (geo_desc_mem_kids.1 hc)).1.symm

lemma geo_desc_kids_card [DecidableRel H.Adj] {d : ℕ} (hdeg : ∀ v, H.degree v ≤ d + 1)
    (hpar : IsBFSForest H X par) (u : V) : (geo_desc_kids par u).card ≤ d + 1 :=
  (card_le_card (geo_desc_kids_sub hpar u)).trans ((card_neighborFinset_eq_degree H u).le.trans
    (hdeg u))

/-- A vertex with a parent `y` has at most `d` children: `y` is a neighbour and not a child. -/
lemma geo_desc_kids_card_of_par [DecidableRel H.Adj] {d : ℕ} (hdeg : ∀ v, H.degree v ≤ d + 1)
    (hpar : IsBFSForest H X par) {u y : V} (hu : par u = some y) :
    (geo_desc_kids par u).card ≤ d := by
  obtain ⟨huy, hdu⟩ := geo_desc_par_some hpar hu
  have hy : y ∈ H.neighborFinset u := (mem_neighborFinset H u y).2 huy
  have hsub : geo_desc_kids par u ⊆ (H.neighborFinset u).erase y := by
    intro c hc
    have hcu := geo_desc_mem_kids.1 hc
    refine mem_erase.2 ⟨fun hcy => ?_, geo_desc_kids_sub hpar u hc⟩
    subst hcy
    have := (geo_desc_par_some hpar hcu).2
    omega
  have h1 := card_le_card hsub
  rw [card_erase_of_mem hy, card_neighborFinset_eq_degree] at h1
  have := hdeg u
  omega

/-- The children step of the count: `#desc(u, k+1) ≤ #kids(u) · B` when every child has `≤ B`
descendants at offset `k`. -/
lemma geo_desc_card_succ (hpar : IsBFSForest H X par) (u : V) (k B : ℕ)
    (hB : ∀ c ∈ geo_desc_kids par u, (geo_desc_set H X par c k).card ≤ B) :
    (geo_desc_set H X par u (k + 1)).card ≤ (geo_desc_kids par u).card * B := by
  calc (geo_desc_set H X par u (k + 1)).card
      ≤ ((geo_desc_kids par u).biUnion (fun c => geo_desc_set H X par c k)).card :=
        card_le_card (geo_desc_set_succ hpar u k)
    _ ≤ ∑ c ∈ geo_desc_kids par u, (geo_desc_set H X par c k).card := card_biUnion_le
    _ ≤ ∑ _c ∈ geo_desc_kids par u, B := sum_le_sum hB
    _ = (geo_desc_kids par u).card * B := by rw [sum_const, smul_eq_mul]

/-- A vertex with a parent has at most `d ^ k` descendants at offset `k`. -/
lemma geo_desc_card_of_par [DecidableRel H.Adj] {d : ℕ} (hdeg : ∀ v, H.degree v ≤ d + 1)
    (hpar : IsBFSForest H X par) :
    ∀ (k : ℕ) (w y : V), par w = some y → (geo_desc_set H X par w k).card ≤ d ^ k
  | 0, w, _, _ => by
    simpa using card_le_card (geo_desc_set_zero (H := H) (X := X) (par := par) w)
  | k + 1, w, y, hw => by
    have h := geo_desc_card_succ hpar w k (d ^ k) fun c hc =>
      geo_desc_card_of_par hdeg hpar k c w (geo_desc_mem_kids.1 hc)
    calc (geo_desc_set H X par w (k + 1)).card ≤ (geo_desc_kids par w).card * d ^ k := h
      _ ≤ d * d ^ k := Nat.mul_le_mul_right _ (geo_desc_kids_card_of_par hdeg hpar hw)
      _ = d ^ (k + 1) := by rw [pow_succ, mul_comm]

/-- Any vertex has at most `(d + 1) d ^ k` descendants at offset `k` (`1 ≤ d`). -/
lemma geo_desc_card [DecidableRel H.Adj] {d : ℕ} (hd : 1 ≤ d)
    (hdeg : ∀ v, H.degree v ≤ d + 1) (hpar : IsBFSForest H X par) (u : V) :
    ∀ k : ℕ, (geo_desc_set H X par u k).card ≤ (d + 1) * d ^ k
  | 0 => by
    have := card_le_card (geo_desc_set_zero (H := H) (X := X) (par := par) u)
    rw [card_singleton] at this
    simp only [pow_zero, mul_one]
    omega
  | k + 1 => by
    have h := geo_desc_card_succ hpar u k (d ^ k) fun c hc =>
      geo_desc_card_of_par hdeg hpar k c u (geo_desc_mem_kids.1 hc)
    calc (geo_desc_set H X par u (k + 1)).card ≤ (geo_desc_kids par u).card * d ^ k := h
      _ ≤ (d + 1) * d ^ k := Nat.mul_le_mul_right _ (geo_desc_kids_card hdeg hpar u)
      _ ≤ (d + 1) * d ^ (k + 1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd (Nat.le_succ k))

end geo_desc_helpers

/-- **[GEO-DESC] proved** (the frozen type `GeoDescStmt d`; arms.md:130 "Exceptional roots cost a
constant each by counting descendants"). -/
theorem geo_desc_proof {d : ℕ} (hd : 2 ≤ d) : GeoDescStmt d := by
  intro V _ _ H _ X par hdeg hpar u k
  have h := geo_desc_card (by omega) hdeg hpar u k
  calc _ ≤ ((geo_desc_set H X par u k).card : ℝ) := by
        apply Nat.cast_le.2
        apply card_le_card
        intro x hx
        simp only [mem_filter, mem_univ, true_and] at hx
        exact geo_desc_mem_set.2 hx
    _ ≤ ((d : ℝ) + 1) * (d : ℝ) ^ k := by exact_mod_cast h

/-- **[GEO-DESC] `geo_desc`** (arms.md:130 "Exceptional roots cost a constant each by counting
descendants"): the plan signature (`PlanSigs.lean`), no `may_assume`. -/
theorem geo_desc {d : ℕ} (hd : 2 ≤ d) :
    GeoDescStmt d := geo_desc_proof hd

end N
end SCArms
end CritFPTAS
