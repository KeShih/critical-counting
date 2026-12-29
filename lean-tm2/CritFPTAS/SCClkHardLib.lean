import CritFPTAS.SCClkHardDefs
import CritFPTAS.SCClkHardN_fhat_bound

/-!
# CLOCKS-HARD (obligation `scclkhard`): shared helper lemmas for node provers (sorry-free)

Design report: `formalization/reports/SCCLKHARD-design.md` §11 (round-1 plan). Proved facts about
the frozen definitions of `SCClkHardDefs.lean` that many node proofs need, collected once so that
parallel provers do not re-derive them. Namespace `CritFPTAS.SCClkHard.L` (no clash with the
template `SCClkHard.lean`, which some scratch files import).

* geometry of the separated roots (clocks.md §10: "These sets are disjoint, with no edges between
  them"): `mem_nbH`, `root_mem_extV`, `nbH_subset_extV`, `walk_of_mem_nbH`, `nbH_sep`,
  `nbH_disjoint`, `pairwiseDisjoint_nbH` (the hypothesis of CLOCK-DISCRETE
  `ClockData.sum_blockLaw_mul_prod`), `not_adj_GS`, `hardB_subset_extV`, `nbH_subset_hardB`,
  `block_unique`, `mem_hardB`;
* the experiment: `hardExp_G/S/B/a/eps` (`rfl`), `cube_of_isHardLabel`, `labAct_nonneg_le`,
  `labAct_hard` (at zero-one labels every activity is `λ_c` or `0`), `hardExp_valid`,
  `isReach_indep`, `rowsLe_nonneg`;
* the block rate: `rateB_eq` (`p̄_y` is the own block's posterior occupancy, by disjointness).

Reused: `SCClkHard.mem_sepRoots`, `SCClkHard.sepRoots_subset`, `SCClkHard.N.card_nbH_le`
(re-exported as `card_nbH_le`), Mathlib `SimpleGraph.Walk.length_append`,
`SimpleGraph.Walk.length_reverse`, `SimpleGraph.Walk.length_cons`, `Finset.sum_eq_single`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS.SCClkHard.L

open Finset SCScores

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-! ## Geometry of the separated roots -/

/-- `x ∈ B_i ↔ x = i ∨ i ~_H x`. -/
theorem mem_nbH {P : DirectedProblem V d} {l : List V} {i x : V} :
    x ∈ SCClkRows.nbH P l i ↔ x = i ∨ (SCForest.exH P l).Adj i x := by
  unfold SCClkRows.nbH
  rw [Finset.mem_insert, SimpleGraph.mem_neighborFinset]

/-- Roots are exterior sites. -/
theorem root_mem_extV {P : DirectedProblem V d} {l : List V} {i : V}
    (hi : i ∈ SCForest.exX P l) : i ∈ SCClkRows.extV P l := by
  have h : i ∉ l.toFinset ∧ ∃ v ∈ l.toFinset, P.GS.Adj v i := by
    simpa [SCForest.exX, SCForest.extRoots] using hi
  obtain ⟨hil, v, -, hvi⟩ := h
  have hvi' : P.G.Adj v i ∧ v ∈ P.S ∧ i ∈ P.S := hvi
  unfold SCClkRows.extV
  exact Finset.mem_sdiff.2 ⟨hvi'.2.2, hil⟩

/-- `B_i ⊆ V(H)` for a root `i`. -/
theorem nbH_subset_extV {P : DirectedProblem V d} {l : List V} {i : V}
    (hi : i ∈ SCForest.exX P l) : SCClkRows.nbH P l i ⊆ SCClkRows.extV P l := by
  intro x hx
  rcases mem_nbH.1 hx with rfl | h
  · exact root_mem_extV hi
  · have h' : (P.G.Adj i x ∧ i ∈ P.S ∧ x ∈ P.S) ∧ i ∉ l.toFinset ∧ x ∉ l.toFinset := h
    unfold SCClkRows.extV
    exact Finset.mem_sdiff.2 ⟨h'.1.2.2, h'.2.2⟩

/-- A site of `B_i` is reached from `i` by a walk of length at most one in `H`. -/
theorem walk_of_mem_nbH {P : DirectedProblem V d} {l : List V} {i x : V}
    (hx : x ∈ SCClkRows.nbH P l i) : ∃ p : (SCForest.exH P l).Walk i x, p.length ≤ 1 := by
  rcases mem_nbH.1 hx with rfl | h
  · exact ⟨SimpleGraph.Walk.nil, by simp⟩
  · exact ⟨SimpleGraph.Walk.cons h SimpleGraph.Walk.nil, by simp⟩

/-- **Separation** (clocks.md §10: "These sets are disjoint, with no edges between them"): for
distinct separated roots `i, j`, a site of `B_i` and a site of `B_j` are distinct and not adjacent
in `H`. -/
theorem nbH_sep {P : DirectedProblem V d} {l : List V} {i j x y : V} (hi : i ∈ sepRoots P l)
    (hj : j ∈ sepRoots P l) (hij : i ≠ j) (hx : x ∈ SCClkRows.nbH P l i)
    (hy : y ∈ SCClkRows.nbH P l j) : x ≠ y ∧ ¬ (SCForest.exH P l).Adj x y := by
  obtain ⟨p, hp⟩ := walk_of_mem_nbH hx
  obtain ⟨q, hq⟩ := walk_of_mem_nbH hy
  have hsep := (mem_sepRoots.1 hi).2 j (mem_sepRoots.1 hj).1 (Ne.symm hij)
  refine ⟨fun hxy => ?_, fun hadj => ?_⟩
  · subst hxy
    have := hsep (p.append q.reverse)
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse] at this
    omega
  · have := hsep (p.append (SimpleGraph.Walk.cons hadj q.reverse))
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
      SimpleGraph.Walk.length_reverse] at this
    omega

/-- Distinct blocks are disjoint. -/
theorem nbH_disjoint {P : DirectedProblem V d} {l : List V} {i j : V} (hi : i ∈ sepRoots P l)
    (hj : j ∈ sepRoots P l) (hij : i ≠ j) :
    Disjoint (SCClkRows.nbH P l i) (SCClkRows.nbH P l j) :=
  Finset.disjoint_left.2 fun _ hx hx' => (nbH_sep hi hj hij hx hx').1 rfl

/-- The blocks are pairwise disjoint (the hypothesis `hdisj` of CLOCK-DISCRETE
`ClockData.sum_blockLaw_mul_prod`). -/
theorem pairwiseDisjoint_nbH (P : DirectedProblem V d) (l : List V) :
    ((sepRoots P l : Finset V) : Set V).PairwiseDisjoint (SCClkRows.nbH P l) :=
  fun _ hi _ hj hij => nbH_disjoint (Finset.mem_coe.1 hi) (Finset.mem_coe.1 hj) hij

/-- No edge of `G[S]` joins two distinct blocks. -/
theorem not_adj_GS {P : DirectedProblem V d} {l : List V} {i j x y : V} (hi : i ∈ sepRoots P l)
    (hj : j ∈ sepRoots P l) (hij : i ≠ j) (hx : x ∈ SCClkRows.nbH P l i)
    (hy : y ∈ SCClkRows.nbH P l j) : ¬ P.GS.Adj x y := by
  intro h
  have hxe := nbH_subset_extV (sepRoots_subset P l hi) hx
  have hye := nbH_subset_extV (sepRoots_subset P l hj) hy
  unfold SCClkRows.extV at hxe hye
  exact (nbH_sep hi hj hij hx hy).2 ⟨h, (Finset.mem_sdiff.1 hxe).2, (Finset.mem_sdiff.1 hye).2⟩

/-- `B ⊆ V(H)`. -/
theorem hardB_subset_extV (P : DirectedProblem V d) (l : List V) :
    hardB P l ⊆ SCClkRows.extV P l := by
  intro x hx
  obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.1 hx
  exact nbH_subset_extV (sepRoots_subset P l hi) hx

/-- `B_i ⊆ B`. -/
theorem nbH_subset_hardB {P : DirectedProblem V d} {l : List V} {i : V} (hi : i ∈ sepRoots P l) :
    SCClkRows.nbH P l i ⊆ hardB P l :=
  Finset.subset_biUnion_of_mem _ hi

/-- `y ∈ B ↔ y ∈ B_i` for some separated root `i`. -/
theorem mem_hardB {P : DirectedProblem V d} {l : List V} {y : V} :
    y ∈ hardB P l ↔ ∃ i ∈ sepRoots P l, y ∈ SCClkRows.nbH P l i :=
  Finset.mem_biUnion

/-- The block of a site of `B` is unique. -/
theorem block_unique {P : DirectedProblem V d} {l : List V} {i j y : V} (hi : i ∈ sepRoots P l)
    (hj : j ∈ sepRoots P l) (hyi : y ∈ SCClkRows.nbH P l i) (hyj : y ∈ SCClkRows.nbH P l j) :
    i = j := by
  by_contra h
  exact (nbH_sep hi hj h hyi hyj).1 rfl

/-- `|B_i| ≤ d + 2` (re-export of the proved `N.card_nbH_le`). -/
theorem card_nbH_le (P : DirectedProblem V d) (l : List V) (i : V) :
    (SCClkRows.nbH P l i).card ≤ d + 2 :=
  N.card_nbH_le P l i

/-! ## The experiment -/

@[simp] theorem hardExp_G (P : DirectedProblem V d) (l : List V) (u : V → ℝ) (ε : ℝ) :
    (hardExp P l u ε).G = P.GS := rfl
@[simp] theorem hardExp_S (P : DirectedProblem V d) (l : List V) (u : V → ℝ) (ε : ℝ) :
    (hardExp P l u ε).S = SCClkRows.extV P l := rfl
@[simp] theorem hardExp_B (P : DirectedProblem V d) (l : List V) (u : V → ℝ) (ε : ℝ) :
    (hardExp P l u ε).B = hardB P l := rfl
@[simp] theorem hardExp_a (P : DirectedProblem V d) (l : List V) (u : V → ℝ) (ε : ℝ) :
    (hardExp P l u ε).a = labAct P l u := rfl
@[simp] theorem hardExp_eps (P : DirectedProblem V d) (l : List V) (u : V → ℝ) (ε : ℝ) :
    (hardExp P l u ε).ε = ε := rfl

/-- Zero-one labels lie in the cube. -/
theorem cube_of_isHardLabel {P : DirectedProblem V d} {l : List V} {u : V → ℝ}
    (hu : IsHardLabel P l u) : u ∈ cube (SCForest.exX P l) := by
  intro i hi
  rcases hu i hi with h | h <;> rw [h] <;> norm_num

/-- Activities `a(u) ∈ [0, λ_c]` for labels in the cube (SPINCORE R-2: all activities `≤ λ_c`). -/
theorem labAct_nonneg_le (hd : 2 ≤ d) {P : DirectedProblem V d} {l : List V} {u : V → ℝ}
    (hu : u ∈ cube (SCForest.exX P l)) (v : V) :
    0 ≤ labAct P l u v ∧ labAct P l u v ≤ lamc d := by
  have hlam := (lamc_pos hd).le
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  unfold labAct
  split_ifs with hv
  · obtain ⟨h0, h1⟩ := hu v hv
    have hb1 : 1 ≤ labB d (u v) := by
      unfold labB
      have := div_nonneg h0 hd1.le
      linarith
    have hb : 0 < labB d (u v) := by linarith
    refine ⟨div_nonneg (mul_nonneg hlam (by linarith)) hb.le, ?_⟩
    rw [div_le_iff₀ hb]
    nlinarith
  · exact ⟨hlam, le_rfl⟩

/-- At zero-one labels every activity is `λ_c` or `0` (hard pins have zero activity). -/
theorem labAct_hard {P : DirectedProblem V d} {l : List V} {u : V → ℝ} (hu : IsHardLabel P l u)
    (v : V) : labAct P l u v = lamc d ∨ labAct P l u v = 0 := by
  unfold labAct
  split_ifs with hv
  · rcases hu v hv with h | h
    · left; rw [h]; unfold labB; simp
    · right; rw [h]; simp
  · left; rfl

/-- The experiment is valid for labels in the cube and `ε ∈ [0,1]`. -/
theorem hardExp_valid (hd : 2 ≤ d) (P : DirectedProblem V d) (l : List V) {u : V → ℝ}
    (hu : u ∈ cube (SCForest.exX P l)) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (hardExp P l u ε).Valid :=
  ⟨fun v => (labAct_nonneg_le hd hu v).1, hε0, hε1⟩

/-- A possible announced set is an independent set of the experiment. -/
theorem isReach_indep {P : DirectedProblem V d} {l : List V} {A : Finset V} (hA : IsReach P l A)
    (u : V → ℝ) (ε : ℝ) : A ∈ indepSets (hardExp P l u ε).G (hardExp P l u ε).S := hA.1

/-- Any covrows bound is nonnegative (the all-empty model assignment has `rowsQ ≥ 0`). -/
theorem rowsLe_nonneg (hd : 2 ≤ d) {P : DirectedProblem V d} {l : List V} {ZZ : ℝ}
    (h : RowsLe P l ZZ) : 0 ≤ ZZ := by
  have hm : ∀ x : V, SCClkRows.IsModel P l
      ((fun _ : V => ((∅ : Finset V), fun _ : V => (0 : ℝ))) x).1
      ((fun _ : V => ((∅ : Finset V), fun _ : V => (0 : ℝ))) x).2 :=
    fun _ => ⟨Finset.empty_subset _, fun _ => ⟨le_rfl, (lamc_pos hd).le⟩⟩
  refine le_trans ?_ (h _ hm)
  unfold SCClkRows.rowsQ
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _

/-! ## The block rate -/

/-- **`p̄_y` is the own block's posterior occupancy** (blocks are disjoint): for `y ∈ B_i`,
`rateB = 1_{y∉A} · P_{B_i}(σ_y = 1 | A ∩ B_i, k)`. -/
theorem rateB_eq {P : DirectedProblem V d} {l : List V} (M : SCClock.ClockData V) {i y : V}
    (hi : i ∈ sepRoots P l) (hy : y ∈ SCClkRows.nbH P l i) (A : Finset V) (k : ℕ) :
    rateB M (sepRoots P l) (SCClkRows.nbH P l) A k y =
      if y ∉ A then (M.restrictB (SCClkRows.nbH P l i)).postMean (A ∩ SCClkRows.nbH P l i) k y
      else 0 := by
  unfold rateB
  rw [Finset.sum_eq_single i]
  · by_cases hyA : y ∈ A <;> simp [hy, hyA]
  · intro j hj hji
    have : y ∉ SCClkRows.nbH P l j := fun hyj => hji (block_unique hj hi hyj hy)
    simp [this]
  · intro h; exact absurd hi h

end CritFPTAS.SCClkHard.L
