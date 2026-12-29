import CritFPTAS.SCCubeDefsTies

/-!
# sncube node M2-MONO (`TieData.m2_mono`), round 1

Workstream `sncube`; design log `reports/SCCUBE-design.md` §10.2 row 11, hint §10.3.11.
Frozen statement: `SCCubeTies.lean:51` (`CritFPTAS.SCCube.TieData.m2_mono`).  No `may_assume`.

Source (`proof/ties.md` §1): "An admissible selection must be closed under `J`."

Proof.  A selection admissible for the fixed set `T ∪ R` is admissible for `T`: its name sets are
pairwise disjoint (unchanged) and disjoint from `T ⊆ T ∪ R`; for `i ∈ T ∪ names`, `J i` lies in
`T ∪ R ∪ names`, and `J i ∈ R` would give `i = J (J i) ∈ R` (`R` is `J`-closed), impossible for
`i ∈ T` (`Disjoint T R`) and for `i` a name of a selected component (its names avoid `R`).  So the
index set of `total23 (T ∪ R)` is contained in that of `total23 T`, and the summands are
nonnegative products of weights.

Reused (Mathlib): `Finset.sum_le_sum_of_subset_of_nonneg`, `Finset.monotone_filter_right`,
`Finset.prod_nonneg`, `Finset.disjoint_union_right`, `Finset.disjoint_left`,
`Finset.mem_biUnion`.  Reused (bundle): `TieData.Admissible`, `TieData.total23`,
`TieData.J_invol`, `TieData.w_nonneg` (`SCCubeDefsTies`).

Helpers live in `CritFPTAS.SCCube.N_m2_mono`.  The node theorem `m2_mono_node` has the template
signature (`frozen-snapshots/sncube/plan/SCCubeNodeTemplates.lean`), and `m2_mono_proof` restates
it verbatim with the frozen type of `m2_mono`.
-/

namespace CritFPTAS.SCCube

open Finset

namespace N_m2_mono

variable {Name Comp : Type*} [DecidableEq Name]

/-- Admissibility is antitone in the fixed set along `J`-closed enlargements disjoint from it: a
selection admissible for `T ∪ R` (`R` closed under `J`, disjoint from `T`) is admissible for `T`. -/
theorem admissible_of_union (D : TieData Name Comp) (T R : Finset Name)
    (hR : ∀ i ∈ R, D.J i ∈ R) (hTR : Disjoint T R) (Sel : Finset Comp)
    (h : D.Admissible (T ∪ R) Sel) : D.Admissible T Sel := by
  obtain ⟨hdisj, hF, hJ⟩ := h
  refine ⟨hdisj, fun c hc => (Finset.disjoint_union_right.1 (hF c hc)).1, ?_⟩
  intro i hi
  have hi' : i ∈ T ∪ R ∪ Sel.biUnion D.names := by
    rcases Finset.mem_union.1 hi with h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
    · exact Finset.mem_union_right _ h
  have hJi := hJ i hi'
  rcases Finset.mem_union.1 hJi with h1 | h1
  · rcases Finset.mem_union.1 h1 with h2 | h2
    · exact Finset.mem_union_left _ h2
    · -- `J i ∈ R` forces `i = J (J i) ∈ R`: impossible
      exfalso
      have hiR : i ∈ R := by
        have := hR (D.J i) h2
        rwa [D.J_invol] at this
      rcases Finset.mem_union.1 hi with h3 | h3
      · exact Finset.disjoint_left.1 hTR h3 hiR
      · obtain ⟨c, hc, hic⟩ := Finset.mem_biUnion.1 h3
        exact Finset.disjoint_left.1 (hF c hc) hic (Finset.mem_union_right _ hiR)
  · exact Finset.mem_union_right _ h1

end N_m2_mono

namespace TieData

variable {Name Comp : Type*} [Fintype Name] [DecidableEq Name] [Fintype Comp] [DecidableEq Comp]
variable (D : TieData Name Comp)

-- `[Fintype Name]` and `[DecidableEq Comp]` are unused by the proof but are part of the frozen
-- statement (the skeleton's `variable` lines); they are kept so that the type is verbatim.
set_option linter.unusedSectionVars false in
/-- **Node M2-MONO** (template signature): fixing in addition a `J`-closed set of names `R`
disjoint from `T` only removes admissible selections, so `Z(T ∪ R) ≤ Z(T)`. -/
theorem m2_mono_node (T R : Finset Name) (hR : ∀ i ∈ R, D.J i ∈ R) (hTR : Disjoint T R) :
    D.total23 (T ∪ R) ≤ D.total23 T := by
  classical
  unfold total23
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun Sel _ _ =>
    Finset.prod_nonneg fun c _ => D.w_nonneg c
  exact Finset.monotone_filter_right _
    fun Sel _ h => N_m2_mono.admissible_of_union D T R hR hTR Sel h

set_option linter.unusedSectionVars false in
/-- The frozen statement of `TieData.m2_mono` (`SCCubeTies.lean:51`), verbatim, proved by
`m2_mono_node`. -/
theorem m2_mono_proof (T R : Finset Name) (hR : ∀ i ∈ R, D.J i ∈ R) (hTR : Disjoint T R) :
    D.total23 (T ∪ R) ≤ D.total23 T :=
  D.m2_mono_node T R hR hTR

end TieData

end CritFPTAS.SCCube
