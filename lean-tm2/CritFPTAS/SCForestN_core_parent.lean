import CritFPTAS.SCForestDefsNodes

/-!
# SC-FOREST node [CORE-PARENT] `core_parent` (obligation `scforest`, leaf helper, deterministic)

Frozen statement: `lean/CritFPTAS/SCForestNodes.lean` (v2, sha256
`6005caab99ed8b21fa952415ff9160879c7a110907d3e8b8242833a15d51fcdb`), theorem
`core_parent {d : ℕ} : CoreParentStmt d`; the proposition `CoreParentStmt` is in
`SCForestDefsNodes.lean` (sha256 `25dc9a0935cc424c685473555bb4c3f8cc66f87c4d1e524ba88145821e7d69b8`).
Proved here as `N.core_parent` (plan convention, report §11.2) and `N.core_parent_proof`, both with the
verbatim type. No hypotheses (`may_assume` is empty).

Source (forest.md §4): "Changing the choice of parents does not change `S_j`, since the contribution
subtracted for each vertex outside the spine is `a^{2r_j(x)}` and that for each spine edge is `a`."

## Proof

Fix a graph `G`, a list `l` with vertex set `vs = V(l)` and a breadth-first forest `par` of `G` from
`vs`.
1. `core_parent_A`: the rooted edges of `G` that are not spine edges; `core_parent_R`: the rooted
   vertices off `vs`; `core_parent_fe par x = s(x, par x)`.
2. `core_parent_forest_iff`: an edge is a forest edge of `par` iff it is `s(x, par x)` for some
   `x ∈ R` (a vertex with a parent is rooted and off `vs`, by the second clause of `IsBFSForest`).
3. `core_parent_image_sub`: forest edges are rooted non-spine edges (their child is off `vs`, and a
   spine edge has both ends on `vs`).
4. `core_parent_fullChords_eq`: `fullChords G l par = A \ image fe R`.
5. `core_parent_injOn`: `fe` is injective on `R` (swapped endpoints would need
   `r(x) = r(x') + 1` and `r(x') = r(x) + 1`).
6. `core_parent_edgeSign`: `edgeSign (s(x, par x)) = a^{2 r(x)}` since `r(par x) + 1 = r(x)`.
7. `core_parent_sum`: `fullS G d l par = Σ_A edgeSign − Σ_{x ∈ R} a^{2 r(x)}` (`Finset.sum_sdiff`,
   `Finset.sum_image`). The right side does not mention `par`.

Reused: Mathlib `Finset.sum_sdiff`, `Finset.sum_image`, `Sym2.eq_iff`, `Sym2.mem_iff`,
`Sym2.lift_mk`, `SimpleGraph.mem_edgeSet`, `SimpleGraph.Adj.reachable`, `List.IsInfix.subset`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCForest
namespace N

open Finset Walks SimpleGraph SCGreen

section

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (l : List V)

open Classical in
/-- The rooted edges of `G` that are not spine edges of `l` (independent of the parents). -/
noncomputable def core_parent_A : Finset (Sym2 V) :=
  univ.filter (fun e => e ∈ G.edgeSet ∧ (∀ x ∈ e, Rooted G l.toFinset x) ∧ ¬ IsSpineEdge l e)

open Classical in
/-- The rooted vertices off the spine `V(l)` (independent of the parents). -/
noncomputable def core_parent_R : Finset V :=
  univ.filter (fun x => Rooted G l.toFinset x ∧ x ∉ l.toFinset)

/-- The forest edge `{x, par x}` of `x` (`{x, x}` when `x` has no parent; only used on `R`). -/
def core_parent_fe (par : V → Option V) (x : V) : Sym2 V := s(x, (par x).getD x)

lemma core_parent_mem_R {x : V} :
    x ∈ core_parent_R G l ↔ Rooted G l.toFinset x ∧ x ∉ l.toFinset := by
  simp only [core_parent_R, Finset.mem_filter, Finset.mem_univ, true_and]

lemma core_parent_mem_A {e : Sym2 V} :
    e ∈ core_parent_A G l ↔
      e ∈ G.edgeSet ∧ (∀ x ∈ e, Rooted G l.toFinset x) ∧ ¬ IsSpineEdge l e := by
  simp only [core_parent_A, Finset.mem_filter, Finset.mem_univ, true_and]

variable {G l}

/-- A vertex of `R` has a parent, adjacent and one level closer to `V(l)`. -/
lemma core_parent_par_of_mem {par : V → Option V} (hpar : IsBFSForest G l.toFinset par) {x : V}
    (hx : x ∈ core_parent_R G l) :
    ∃ y, par x = some y ∧ G.Adj x y ∧ depth G l.toFinset y + 1 = depth G l.toFinset x :=
  (hpar x).1 ((core_parent_mem_R G l).1 hx)

/-- A vertex with a parent lies in `R`. -/
lemma core_parent_mem_R_of_some {par : V → Option V} (hpar : IsBFSForest G l.toFinset par)
    {x y : V} (h : par x = some y) : x ∈ core_parent_R G l := by
  rw [core_parent_mem_R]
  by_contra hc
  have hor : x ∈ l.toFinset ∨ ¬ Rooted G l.toFinset x := by
    rcases not_and_or.1 hc with h1 | h1
    · exact Or.inr h1
    · exact Or.inl (not_not.1 h1)
  rw [(hpar x).2 hor] at h
  exact absurd h (by simp)

lemma core_parent_fe_eq {par : V → Option V} {x y : V} (h : par x = some y) :
    core_parent_fe par x = s(x, y) := by
  simp [core_parent_fe, h]

/-- Forest edges are exactly the edges `s(x, par x)`, `x ∈ R`. -/
lemma core_parent_forest_iff {par : V → Option V} (hpar : IsBFSForest G l.toFinset par)
    (e : Sym2 V) :
    IsForestEdge par e ↔ e ∈ (core_parent_R G l).image (core_parent_fe par) := by
  constructor
  · rintro ⟨x, y, rfl, h⟩
    exact Finset.mem_image.2 ⟨x, core_parent_mem_R_of_some hpar h, core_parent_fe_eq h⟩
  · intro he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨y, hy, -, -⟩ := core_parent_par_of_mem hpar hx
    exact ⟨x, y, core_parent_fe_eq hy, hy⟩

variable (l) in
/-- An edge with an endpoint off `V(l)` is not a spine edge. -/
lemma core_parent_not_spine {x y : V} (hx : x ∉ l.toFinset) : ¬ IsSpineEdge l s(x, y) := by
  rintro ⟨a, b, hab, hinf⟩
  have hxe : x ∈ s(a, b) := by rw [← hab]; exact Sym2.mem_mk_left x y
  have hsub := hinf.subset
  rcases Sym2.mem_iff.1 hxe with rfl | rfl
  · exact hx (List.mem_toFinset.2 (hsub (by simp)))
  · exact hx (List.mem_toFinset.2 (hsub (by simp)))

/-- Forest edges are rooted non-spine edges. -/
lemma core_parent_image_sub {par : V → Option V} (hpar : IsBFSForest G l.toFinset par) :
    (core_parent_R G l).image (core_parent_fe par) ⊆ core_parent_A G l := by
  intro e he
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 he
  obtain ⟨y, hy, hadj, -⟩ := core_parent_par_of_mem hpar hx
  obtain ⟨⟨i, hi, hreach⟩, hxl⟩ := (core_parent_mem_R G l).1 hx
  rw [core_parent_fe_eq hy, core_parent_mem_A]
  refine ⟨(SimpleGraph.mem_edgeSet G).2 hadj, ?_, core_parent_not_spine l hxl⟩
  intro z hz
  rcases Sym2.mem_iff.1 hz with rfl | rfl
  · exact ⟨i, hi, hreach⟩
  · exact ⟨i, hi, hadj.symm.reachable.trans hreach⟩

/-- The chords of the full tree are the rooted non-spine edges minus the forest edges. -/
lemma core_parent_fullChords_eq {par : V → Option V} (hpar : IsBFSForest G l.toFinset par) :
    fullChords G l par = core_parent_A G l \ (core_parent_R G l).image (core_parent_fe par) := by
  ext e
  rw [Finset.mem_sdiff, ← core_parent_forest_iff hpar e, core_parent_mem_A]
  simp only [fullChords, chords, IsChord, Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

/-- `x ↦ s(x, par x)` is injective on `R`. -/
lemma core_parent_injOn {par : V → Option V} (hpar : IsBFSForest G l.toFinset par) :
    Set.InjOn (core_parent_fe par) (core_parent_R G l : Set V) := by
  intro x hx x' hx' hxx
  obtain ⟨y, hy, -, hdy⟩ := core_parent_par_of_mem hpar (Finset.mem_coe.1 hx)
  obtain ⟨y', hy', -, hdy'⟩ := core_parent_par_of_mem hpar (Finset.mem_coe.1 hx')
  rw [core_parent_fe_eq hy, core_parent_fe_eq hy'] at hxx
  rcases Sym2.eq_iff.1 hxx with ⟨h1, -⟩ | ⟨h1, h2⟩
  · exact h1
  · subst h1; subst h2; omega

/-- The sign of a forest edge: `a^{r(x) + r(par x) + 1} = a^{2 r(x)}`. -/
lemma core_parent_edgeSign {par : V → Option V} (hpar : IsBFSForest G l.toFinset par) (d : ℕ)
    {x : V} (hx : x ∈ core_parent_R G l) :
    edgeSign G l.toFinset d (core_parent_fe par x) =
      (-(d : ℝ)⁻¹) ^ (2 * depth G l.toFinset x) := by
  obtain ⟨y, hy, -, hdy⟩ := core_parent_par_of_mem hpar hx
  rw [core_parent_fe_eq hy]
  simp only [edgeSign, Sym2.lift_mk]
  congr 1
  omega

/-- **The parent-free formula for `S_j`**: `S_j = Σ_{rooted non-spine edges} a^{r(x)+r(y)+1}
− Σ_{rooted x ∉ V(l)} a^{2 r(x)}`. -/
theorem core_parent_sum {par : V → Option V} (hpar : IsBFSForest G l.toFinset par) (d : ℕ) :
    fullS G d l par = ∑ e ∈ core_parent_A G l, edgeSign G l.toFinset d e -
      ∑ x ∈ core_parent_R G l, (-(d : ℝ)⁻¹) ^ (2 * depth G l.toFinset x) := by
  rw [← Finset.sum_sdiff (f := edgeSign G l.toFinset d) (core_parent_image_sub hpar),
    Finset.sum_image (core_parent_injOn hpar), ← core_parent_fullChords_eq hpar,
    Finset.sum_congr rfl fun x hx => core_parent_edgeSign hpar d hx]
  unfold fullS
  ring

end

/-- **[CORE-PARENT] `S_j` does not depend on the parents** (forest.md §4: "Changing the choice of
parents does not change `S_j`, since the contribution subtracted for each vertex outside the spine is
`a^{2r_j(x)}` and that for each spine edge is `a`"). The statement is `CoreParentStmt`.
Deterministic. Used by [F11-CORE]. -/
theorem core_parent {d : ℕ} : CoreParentStmt d := by
  intro V _ _ G l par par' hpar hpar'
  rw [core_parent_sum hpar d, core_parent_sum hpar' d]

/-- The frozen statement of `core_parent`, verbatim, under the name requested by the workflow. -/
theorem core_parent_proof {d : ℕ} : CoreParentStmt d := core_parent

end N
end SCForest
end CritFPTAS
