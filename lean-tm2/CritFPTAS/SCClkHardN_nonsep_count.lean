import CritFPTAS.SCClkHardSubDefs

/-!
# CLOCKS-HARD export `nonsep_count` (proof; obligation `scclkhard`, round 1)

Proves the round-1 export `SCClkHard.NonSepStmt d` (`SCClkHardSubDefs.lean`; review P3) from the
frozen CLOCKS-ROWS statement `SCClkRows.RootCostStmt d` ((C4); `frozen/scclkrows/SCClkRowsDefsStmt.lean`,
sha256 `a3bc18364e35ddaa3f9c40fa6bbfd4d4f94859c8dc38120d454b5af931c9d118`; discharged in the root by
`SCClkRows.rootcost`). Imports only sorry-free modules.

Source: clocks.md §10, "Let `X_g⊂X` be the centers at `H`-distance greater than three from every
other center. The number excluded is `O(Z)` by (C4) for horizon three."

Proof. A root `i ∉ X_g` has another root `j` and an `H`-walk `i → j` of length `≤ 3`; its bypass is a
path of length `≤ 3`, so `G^H_{≤3}(i,j) ≥ d^{-3}`. With the trivial path `G^H_{≤0}(i,i) ≥ 1`, the
(C4) contact sum at `(w,h) = (0,3)` gives `|X∖X_g| ≤ d³·rootContact(0,3) ≤ 25d³C₂·Z` (deterministic
part: `card_nonsep_le`).

Reused: `SCClkHard.mem_sepRoots`, `SCGreen.greenLe`, `SCGreen.greenLe_nonneg`, Mathlib
`SimpleGraph.Walk.toPath`, `SimpleGraph.Walk.length_bypass_le_length`, `pow_le_pow_of_le_one`,
`inv_le_one_of_one_le₀`, `Finset.single_le_sum`, `Finset.sum_le_sum_of_subset_of_nonneg`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS.SCClkHard.N

open Finset SCScores

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- A root outside `X_g` has another root within `H`-distance three. -/
theorem exists_close_of_not_sep {P : DirectedProblem V d} {l : List V} {i : V}
    (hi : i ∈ SCForest.exX P l) (hns : i ∉ sepRoots P l) :
    ∃ j ∈ SCForest.exX P l, j ≠ i ∧ ∃ p : (SCForest.exH P l).Walk i j, p.length ≤ 3 := by
  rw [mem_sepRoots] at hns
  push Not at hns
  exact hns hi

/-- A walk of length `≤ h` gives `G_{≤h}(x,y) ≥ d^{-h}` (through its bypass path). -/
theorem pow_le_greenLe (hd : 1 ≤ d) (G : SimpleGraph V) [DecidableRel G.Adj] {x y : V}
    (p : G.Walk x y) {h : ℕ} (hp : p.length ≤ h) :
    ((d : ℝ)⁻¹) ^ h ≤ SCGreen.greenLe G d h x y := by
  unfold SCGreen.greenLe
  have hlen : p.bypass.length ≤ h := (SimpleGraph.Walk.length_bypass_le_length p).trans hp
  have hmem : p.toPath ∈ (univ : Finset (G.Path x y)).filter (fun q => q.1.length ≤ h) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hlen
  have hinv : ((d : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hd)
  have hinv0 : (0 : ℝ) ≤ ((d : ℝ))⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun q : G.Path x y => ((d : ℝ)⁻¹) ^ q.1.length) (fun q _ => pow_nonneg hinv0 _) hmem)
  exact pow_le_pow_of_le_one hinv0 hinv hlen

/-- **Deterministic count**: `|X ∖ X_g| ≤ d³ · Σ_{i∈X,x} G^H_{≤0}(i,x) Σ_{y∈X∖{i}} G^H_{≤3}(x,y)`. -/
theorem card_nonsep_le (hd : 1 ≤ d) (P : DirectedProblem V d) (l : List V) :
    ((SCForest.exX P l \ sepRoots P l).card : ℝ) ≤
      (d : ℝ) ^ 3 * SCClkRows.rootContact P l 0 3 := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hF0 : ∀ x i : V, 0 ≤ ∑ y ∈ (SCForest.exX P l).erase i,
      SCGreen.greenLe (SCForest.exH P l) d 3 x y :=
    fun x i => Finset.sum_nonneg fun y _ => SCGreen.greenLe_nonneg _ _ _ _ _
  have hA : ∀ i : V, ∑ y ∈ (SCForest.exX P l).erase i, SCGreen.greenLe (SCForest.exH P l) d 3 i y ≤
      ∑ x, SCGreen.greenLe (SCForest.exH P l) d 0 i x *
        ∑ y ∈ (SCForest.exX P l).erase i, SCGreen.greenLe (SCForest.exH P l) d 3 x y := by
    intro i
    have h1 : 1 ≤ SCGreen.greenLe (SCForest.exH P l) d 0 i i := by
      have := pow_le_greenLe hd (SCForest.exH P l) (SimpleGraph.Walk.nil : (SCForest.exH P l).Walk i i)
        (h := 0) le_rfl
      simpa using this
    calc ∑ y ∈ (SCForest.exX P l).erase i, SCGreen.greenLe (SCForest.exH P l) d 3 i y
        ≤ SCGreen.greenLe (SCForest.exH P l) d 0 i i *
            ∑ y ∈ (SCForest.exX P l).erase i, SCGreen.greenLe (SCForest.exH P l) d 3 i y :=
          le_mul_of_one_le_left (hF0 i i) h1
      _ ≤ ∑ x, SCGreen.greenLe (SCForest.exH P l) d 0 i x *
            ∑ y ∈ (SCForest.exX P l).erase i, SCGreen.greenLe (SCForest.exH P l) d 3 x y :=
          Finset.single_le_sum (f := fun x => SCGreen.greenLe (SCForest.exH P l) d 0 i x *
              ∑ y ∈ (SCForest.exX P l).erase i, SCGreen.greenLe (SCForest.exH P l) d 3 x y)
            (fun x _ => mul_nonneg (SCGreen.greenLe_nonneg _ _ _ _ _) (hF0 x i)) (Finset.mem_univ i)
  have hC : ∀ i ∈ SCForest.exX P l \ sepRoots P l, ((d : ℝ)⁻¹) ^ 3 ≤
      ∑ y ∈ (SCForest.exX P l).erase i, SCGreen.greenLe (SCForest.exH P l) d 3 i y := by
    intro i hi
    obtain ⟨hiX, hns⟩ := Finset.mem_sdiff.1 hi
    obtain ⟨j, hj, hji, p, hp⟩ := exists_close_of_not_sep hiX hns
    refine le_trans (pow_le_greenLe hd (SCForest.exH P l) p hp) ?_
    exact Finset.single_le_sum (f := fun y => SCGreen.greenLe (SCForest.exH P l) d 3 i y)
      (fun y _ => SCGreen.greenLe_nonneg _ _ _ _ _) (Finset.mem_erase.2 ⟨hji, hj⟩)
  have hB : ((SCForest.exX P l \ sepRoots P l).card : ℝ) * ((d : ℝ)⁻¹) ^ 3 ≤
      SCClkRows.rootContact P l 0 3 := by
    calc ((SCForest.exX P l \ sepRoots P l).card : ℝ) * ((d : ℝ)⁻¹) ^ 3
        = ∑ _i ∈ SCForest.exX P l \ sepRoots P l, ((d : ℝ)⁻¹) ^ 3 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ SCForest.exX P l \ sepRoots P l,
            ∑ y ∈ (SCForest.exX P l).erase i, SCGreen.greenLe (SCForest.exH P l) d 3 i y :=
          Finset.sum_le_sum hC
      _ ≤ ∑ i ∈ SCForest.exX P l,
            ∑ y ∈ (SCForest.exX P l).erase i, SCGreen.greenLe (SCForest.exH P l) d 3 i y :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun i _ _ => hF0 i i)
      _ ≤ ∑ i ∈ SCForest.exX P l, ∑ x, SCGreen.greenLe (SCForest.exH P l) d 0 i x *
            ∑ y ∈ (SCForest.exX P l).erase i, SCGreen.greenLe (SCForest.exH P l) d 3 x y :=
          Finset.sum_le_sum fun i _ => hA i
      _ = SCClkRows.rootContact P l 0 3 := rfl
  have hd3 : (d : ℝ) ^ 3 * ((d : ℝ)⁻¹) ^ 3 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hdpos.ne', one_pow]
  calc ((SCForest.exX P l \ sepRoots P l).card : ℝ)
      = (d : ℝ) ^ 3 * (((SCForest.exX P l \ sepRoots P l).card : ℝ) * ((d : ℝ)⁻¹) ^ 3) := by
        rw [mul_left_comm, hd3, mul_one]
    _ ≤ (d : ℝ) ^ 3 * SCClkRows.rootContact P l 0 3 :=
        mul_le_mul_of_nonneg_left hB (by positivity)

/-- **nonsep_count** (export, review P3): `|X ∖ X_g| = O(Z)` with the (C4) charge. Interface:
`SCClkRows.RootCostStmt d` (frozen CLOCKS-ROWS). -/
theorem nonsep_count {d : ℕ} (hd : 2 ≤ d) (hc4 : SCClkRows.RootCostStmt d) : NonSepStmt d := by
  obtain ⟨c, C₁, C₂, hc, hC₂, H⟩ := hc4
  refine ⟨c, C₁, (d : ℝ) ^ 3 * (25 * C₂), hc, by positivity, fun V _ _ P n hn N => ?_⟩
  obtain ⟨Z, hZ, B⟩ := H V P n hn N
  refine ⟨Z, hZ, fun w t ht hl => ?_⟩
  have h1 := card_nonsep_le (by omega) P (SCClkRows.preP P w t ht)
  have h2 : SCClkRows.rootContact P (SCClkRows.preP P w t ht) 0 3 ≤
      C₂ * (((0 : ℕ) : ℝ) + ((3 : ℕ) : ℝ) + 2) ^ 2 * Z w := (B w t ht hl).2.1 0 3
  have h3 : C₂ * (((0 : ℕ) : ℝ) + ((3 : ℕ) : ℝ) + 2) ^ 2 * Z w = 25 * C₂ * Z w := by
    push_cast; ring
  have hd3 : (0 : ℝ) ≤ (d : ℝ) ^ 3 := by positivity
  calc ((SCForest.exX P (SCClkRows.preP P w t ht) \
          sepRoots P (SCClkRows.preP P w t ht)).card : ℝ)
      ≤ (d : ℝ) ^ 3 * SCClkRows.rootContact P (SCClkRows.preP P w t ht) 0 3 := h1
    _ ≤ (d : ℝ) ^ 3 * (25 * C₂ * Z w) := mul_le_mul_of_nonneg_left (h2.trans h3.le) hd3
    _ = (d : ℝ) ^ 3 * (25 * C₂) * Z w := by ring

end CritFPTAS.SCClkHard.N
