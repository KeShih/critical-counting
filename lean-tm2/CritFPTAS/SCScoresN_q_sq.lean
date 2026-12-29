import CritFPTAS.SCScoresSubDefs

/-!
# SC-SCORES node `q_sq` (proof; obligation `scclkhard`, round 1)

Proves the frozen statement `SCScores.QSqStmt` (`SCScoresDefs.lean`, frozen sha256
`39cf4de5a63d4dfd6524e2d25e1cd8de0fdd055ebfe40c5ca64d0f5f3b4bb6ab`; node `q_sq` of
`SCScoresNodes.lean:51`) from the frozen `may_assume` statements `SMaxStmt`, `SCompareStmt`
(`SCScoresDefs.lean`) and `MATaylorStmt` (`SCScoresSubDefs.lean`, frozen sha256
`3d22a5d15823e17b8f0ab709e064d2bfaa3973789e0f306408aab90b7724ed90`), taken as explicit hypotheses
`H_s_max`, `H_s_compare`, `H_ma_taylor` in this order (design report §11.3; `PlanSig.q_sq` of
`plan/FinalDraft.lean`). `H_s_max` is not used (the maximizers are given by the `IsSMax`
hypotheses of the statement). Imports only the sorry-free module `SCScoresSubDefs`.

Source: scores.md, (Qredraw): "`Q_j ≤ C`, `Σ_j Q_j² ≤ C(Z+S(u))`. Here we used the Lipschitz bound
on `z`" (with `Σ_j r_j²` in place of `CZ`).

Route (design report §11.4, hint for `q_sq`):
* `r_j ≤ C₀`: `csSup_le`, `√(Σ_{i≠j} H_{ij}²) ≤ Σ_{i≠j} |H_{ij}| = Σ_{i≠j} |H_{ji}| ≤ C₀` (symmetry of `H₂`
  and the row-sum part of `MABounds`); `|z_j| ≤ C₀` on the cube and `v^ρ` lies in the cube, so
  `Q_j ≤ 4C₀`.
* `Q_j² ≤ 4(r_j² + z_j(u)² + z_j(v⁺)² + z_j(v⁻)²)`; `‖z(v^ρ)‖² ≤ 2‖z(u)‖² + 2‖z(v^ρ)−z(u)‖²
  ≤ 2‖z(u)‖² + 2C₀²‖v^ρ−u‖² ≤ 2‖z(u)‖² + 2C₀²‖h^ρ‖²` (Lipschitz part of `H_ma_taylor`, and
  `((1−u)a−ub)² ≤ a²+b²`); `‖h^ρ‖² ≤ C_S‖z(u)‖²` and `c_S‖z(u)‖² ≤ S(u)` (`H_s_compare`).
* Constant: `C = max(4C₀, max(4, (20 + 16C₀²C_S)/c_S))`, chosen after `C₀, A` (and the constants
  `c_S, C_S` of `H_s_compare C₀ A`) and before every input.

Reused: `SCScores.maH`, `maR`, `qRedraw`, `vmap`, `hbox`, `cube`, `MABounds` (definitions); Mathlib
`csSup_le`, `Set.Nonempty.image`, `Real.sqrt_le_left`, `Finset.sum_sq_le_sq_sum_of_nonneg`, `sq_abs`,
`Finset.pair_comm`, `Finset.sum_le_sum_of_subset_of_nonneg`, `Finset.erase_subset`,
`Finset.sum_add_distrib`, `Finset.mul_sum`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS.SCScores.N

open Finset

section aux

variable {ι : Type*} [DecidableEq ι]

/-- `H₂` is symmetric (`{i,j} = {j,i}`). -/
theorem q_sq_maH_symm (X : Finset ι) (c : Finset ι → ℝ) (u : ι → ℝ) (i j : ι) :
    maH X c u i j = maH X c u j i := by
  unfold maH
  by_cases h : i = j
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h), Finset.pair_comm i j]
    ring

/-- `v = vmap u h` lies in the cube for `u` in the cube and `h` in the box. -/
theorem q_sq_vmap_mem_cube {X : Finset ι} {u : ι → ℝ} (hu : u ∈ cube X) {h : ι → ℝ × ℝ}
    (hh : h ∈ hbox X) : vmap u h ∈ cube X := by
  intro i hi
  obtain ⟨hu0, hu1⟩ := hu i hi
  obtain ⟨h1, h2, h3, h4⟩ := (hh i).1 hi
  unfold vmap
  have e1 : 0 ≤ (1 - u i) * (h i).1 := mul_nonneg (sub_nonneg.2 hu1) h1
  have e2 : 0 ≤ u i * (1 - (h i).2) := mul_nonneg hu0 (sub_nonneg.2 h4)
  have e3 : 0 ≤ u i * (h i).2 := mul_nonneg hu0 h3
  have e4 : 0 ≤ (1 - u i) * (1 - (h i).1) := mul_nonneg (sub_nonneg.2 hu1) (sub_nonneg.2 h2)
  constructor <;> nlinarith

/-- `‖v − u‖² ≤ ‖h‖²` for `v = vmap u h` (coordinatewise `((1−u)a − ub)² ≤ a² + b²`). -/
theorem q_sq_vmap_sub_sq {X : Finset ι} {u : ι → ℝ} (hu : u ∈ cube X) {h : ι → ℝ × ℝ}
    (hh : h ∈ hbox X) :
    ∑ i ∈ X, (vmap u h i - u i) ^ 2 ≤ ∑ i ∈ X, ((h i).1 ^ 2 + (h i).2 ^ 2) := by
  refine Finset.sum_le_sum fun i hi => ?_
  obtain ⟨hu0, hu1⟩ := hu i hi
  obtain ⟨h1, h2, h3, h4⟩ := (hh i).1 hi
  unfold vmap
  have e : u i + (1 - u i) * (h i).1 - u i * (h i).2 - u i =
      (1 - u i) * (h i).1 - u i * (h i).2 := by ring
  rw [e]
  have hp0 : 0 ≤ 1 - u i := sub_nonneg.2 hu1
  have hp2 : (1 - u i) ^ 2 ≤ 1 := by nlinarith
  have hu2 : u i ^ 2 ≤ 1 := by nlinarith
  have k1 : (1 - u i) ^ 2 * (h i).1 ^ 2 ≤ (h i).1 ^ 2 := by
    have := mul_le_mul_of_nonneg_right hp2 (sq_nonneg (h i).1); linarith
  have k2 : u i ^ 2 * (h i).2 ^ 2 ≤ (h i).2 ^ 2 := by
    have := mul_le_mul_of_nonneg_right hu2 (sq_nonneg (h i).2); linarith
  have k3 : 0 ≤ (1 - u i) * u i * (h i).1 * (h i).2 :=
    mul_nonneg (mul_nonneg (mul_nonneg hp0 hu0) h1) h3
  nlinarith

/-- `(a + |b| + |c| + |e|)² ≤ 4(a² + b² + c² + e²)`. -/
theorem q_sq_four (a b c e : ℝ) :
    (a + |b| + |c| + |e|) ^ 2 ≤ 4 * a ^ 2 + 4 * b ^ 2 + 4 * c ^ 2 + 4 * e ^ 2 := by
  have hb := sq_abs b
  have hc := sq_abs c
  have he := sq_abs e
  nlinarith [sq_nonneg (a - |b|), sq_nonneg (a - |c|), sq_nonneg (a - |e|),
    sq_nonneg (|b| - |c|), sq_nonneg (|b| - |e|), sq_nonneg (|c| - |e|)]

/-- `r_j ≤ C₀` under `MABounds` (`csSup_le`; `√(Σ x²) ≤ Σ |x|`; symmetry and row sums of `H₂`). -/
theorem q_sq_maR_le {X : Finset ι} {c : Finset ι → ℝ} {C₀ : ℝ} (hB : MABounds X c C₀)
    {u : ι → ℝ} (hu : u ∈ cube X) {j : ι} (hj : j ∈ X) : maR X c j ≤ C₀ := by
  unfold maR
  refine csSup_le (Set.Nonempty.image _ ⟨u, hu⟩) ?_
  rintro _ ⟨w, hw, rfl⟩
  dsimp only
  calc Real.sqrt (∑ i ∈ X.erase j, maH X c w i j ^ 2)
      ≤ ∑ i ∈ X.erase j, |maH X c w i j| := by
        rw [Real.sqrt_le_left (Finset.sum_nonneg fun i _ => abs_nonneg _)]
        calc ∑ i ∈ X.erase j, maH X c w i j ^ 2
            = ∑ i ∈ X.erase j, |maH X c w i j| ^ 2 :=
              Finset.sum_congr rfl fun i _ => (sq_abs _).symm
          _ ≤ (∑ i ∈ X.erase j, |maH X c w i j|) ^ 2 :=
              Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => abs_nonneg _
    _ = ∑ i ∈ X.erase j, |maH X c w j i| :=
        Finset.sum_congr rfl fun i _ => by rw [q_sq_maH_symm X c w i j]
    _ ≤ ∑ i ∈ X, |maH X c w j i| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset j X)
          (fun _ _ _ => abs_nonneg _)
    _ ≤ C₀ := hB.2.2 w hw j hj

/-- `‖z(v)‖² ≤ 2‖z(u)‖² + 2C₀²‖h‖²` for `v = vmap u h` (Lipschitz part of `MATaylorStmt`). -/
theorem q_sq_zsq_vmap (H_ma_taylor : MATaylorStmt) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {ι : Type}
    [Fintype ι] [DecidableEq ι] {X : Finset ι} {c : Finset ι → ℝ} (hB : MABounds X c C₀)
    {u : ι → ℝ} (hu : u ∈ cube X) {h : ι → ℝ × ℝ} (hh : h ∈ hbox X) :
    maZsq X c (vmap u h) ≤
      2 * maZsq X c u + 2 * C₀ ^ 2 * ∑ i ∈ X, ((h i).1 ^ 2 + (h i).2 ^ 2) := by
  have hv := q_sq_vmap_mem_cube hu hh
  have hL := (H_ma_taylor C₀ hC₀ X c hB u hu (vmap u h) hv).2
  have hvu := q_sq_vmap_sub_sq hu hh
  have hpt : ∑ i ∈ X, maZ X c (vmap u h) i ^ 2 ≤
      ∑ i ∈ X, (2 * maZ X c u i ^ 2 + 2 * (maZ X c (vmap u h) i - maZ X c u i) ^ 2) :=
    Finset.sum_le_sum fun i _ => by
      nlinarith [sq_nonneg (maZ X c (vmap u h) i - 2 * maZ X c u i)]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hpt
  unfold maZsq
  have hC2 : 0 ≤ C₀ ^ 2 := sq_nonneg C₀
  have := mul_le_mul_of_nonneg_left hvu hC2
  linarith

end aux

set_option linter.unusedVariables false in
/-- **q_sq** (frozen `QSqStmt`, signature `PlanSig.q_sq`): `Q_j ≤ C` and
`Σ_j Q_j² ≤ C(Σ_j r_j² + S(u))`. (`H_s_max` is part of the binding signature and unused.) -/
theorem q_sq (H_s_max : _root_.CritFPTAS.SCScores.SMaxStmt)
    (H_s_compare : _root_.CritFPTAS.SCScores.SCompareStmt)
    (H_ma_taylor : _root_.CritFPTAS.SCScores.MATaylorStmt) : QSqStmt := by
  intro C₀ A hC₀ hA
  obtain ⟨cS, CS, hcS, hCS, hcmp⟩ := H_s_compare C₀ A hC₀ hA
  set K : ℝ := (20 + 16 * C₀ ^ 2 * CS) / cS with hK
  have hK0 : 0 ≤ K := div_nonneg (by positivity) hcS.le
  set M : ℝ := max (4 * C₀) (max 4 K) with hM
  have hM4C : 4 * C₀ ≤ M := le_max_left _ _
  have hM4 : 4 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hMK : K ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨M, by linarith, ?_⟩
  intro ι _ _ X c hB u hu hp hm hhp hhm
  have hvp : vmap u hp ∈ cube X := q_sq_vmap_mem_cube hu hhp.1
  have hvm : vmap u hm ∈ cube X := q_sq_vmap_mem_cube hu hhm.1
  obtain ⟨hlo, -, hhb⟩ := hcmp X c hB u hu
  have hhp2 := hhb 1 (Or.inl rfl) hp hhp
  have hhm2 := hhb (-1) (Or.inr rfl) hm hhm
  refine ⟨fun j hj => ?_, ?_⟩
  · -- `Q_j ≤ 4C₀ ≤ M`
    unfold qRedraw
    have h1 := q_sq_maR_le hB hu hj
    have h2 := hB.2.1 u hu j hj
    have h3 := hB.2.1 _ hvp j hj
    have h4 := hB.2.1 _ hvm j hj
    linarith
  · -- the square sum
    have hZ0 : 0 ≤ maZsq X c u := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hR0 : 0 ≤ ∑ j ∈ X, maR X c j ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hS0 : 0 ≤ sFun X c A u := le_trans (mul_nonneg hcS.le hZ0) hlo
    have hQ : ∑ j ∈ X, qRedraw X c j u hp hm ^ 2 ≤
        4 * ∑ j ∈ X, maR X c j ^ 2 + 4 * maZsq X c u + 4 * maZsq X c (vmap u hp) +
          4 * maZsq X c (vmap u hm) := by
      have := Finset.sum_le_sum fun j (_ : j ∈ X) =>
        q_sq_four (maR X c j) (maZ X c u j) (maZ X c (vmap u hp) j) (maZ X c (vmap u hm) j)
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at this
      unfold qRedraw maZsq
      exact this
    have hp' := q_sq_zsq_vmap H_ma_taylor hC₀ hB hu hhp.1
    have hm' := q_sq_zsq_vmap H_ma_taylor hC₀ hB hu hhm.1
    have hC2 : 0 ≤ 2 * C₀ ^ 2 := by positivity
    have hp'' := mul_le_mul_of_nonneg_left hhp2 hC2
    have hm'' := mul_le_mul_of_nonneg_left hhm2 hC2
    have hsum : ∑ j ∈ X, qRedraw X c j u hp hm ^ 2 ≤
        4 * ∑ j ∈ X, maR X c j ^ 2 + (20 + 16 * C₀ ^ 2 * CS) * maZsq X c u := by
      linarith
    have hKZ : K * (cS * maZsq X c u) = (20 + 16 * C₀ ^ 2 * CS) * maZsq X c u := by
      rw [hK, ← mul_assoc, div_mul_cancel₀ _ hcS.ne']
    have hKS : K * (cS * maZsq X c u) ≤ K * sFun X c A u := mul_le_mul_of_nonneg_left hlo hK0
    calc ∑ j ∈ X, qRedraw X c j u hp hm ^ 2
        ≤ 4 * ∑ j ∈ X, maR X c j ^ 2 + K * sFun X c A u := by linarith
      _ ≤ M * ∑ j ∈ X, maR X c j ^ 2 + M * sFun X c A u :=
          add_le_add (mul_le_mul_of_nonneg_right hM4 hR0) (mul_le_mul_of_nonneg_right hMK hS0)
      _ = M * (∑ j ∈ X, maR X c j ^ 2 + sFun X c A u) := by ring

/-- `q_sq_proof`: the same lemma under the name requested by the round-1 prover task. -/
theorem q_sq_proof (H_s_max : _root_.CritFPTAS.SCScores.SMaxStmt)
    (H_s_compare : _root_.CritFPTAS.SCScores.SCompareStmt)
    (H_ma_taylor : _root_.CritFPTAS.SCScores.MATaylorStmt) : QSqStmt :=
  q_sq H_s_max H_s_compare H_ma_taylor

end CritFPTAS.SCScores.N

