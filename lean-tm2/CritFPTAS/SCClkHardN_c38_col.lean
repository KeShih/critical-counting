import CritFPTAS.SCClkHardDefs
import CritFPTAS.SCClkHardLib
import CritFPTAS.sngenFinal
import CritFPTAS.SCClkRowsRd
import CritFPTAS.SCClockEst

/-!
# CLOCKS-HARD node `c38_col` (proof; obligation `scclkhard`)

Proves `SCClkHard.C38ColStmt d` (`SCClkHardDefs.lean:375`, `SCClkHardNodes.lean:118`,
`paper/parts/hard.tex:73`), providing `N.c38_col` and `c38_col_proof`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCClkHard
namespace N

open Finset SCScores

section aux

/-- Triangle inequality for `List.sum` (`scclkrowsN_covsum_row.lean:283`). -/
theorem c38_col_list_abs_sum_le {α : Type*} (L : List α) (f : α → ℝ) :
    |(L.map f).sum| ≤ (L.map (fun a => |f a|)).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add le_rfl ih)

/-- Swap a `Finset.sum` with a `List.sum` (`scclkrowsN_covsum_row.lean:278`). -/
theorem c38_col_sum_list_swap {α β : Type*} (L : List α) (s : Finset β) (g : α → β → ℝ) :
    ∑ z ∈ s, (L.map (fun p => g p z)).sum = (L.map (fun p => ∑ z ∈ s, g p z)).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, sum_add_distrib, ih]

/-- Nonnegative weights summed over stopped paths `opathsUN` are bounded by summing `opathsN` over `U` (`SCGenAPI.lean:67`). -/
theorem c38_col_opathsUN_sum_le {V : Type*} [DecidableEq V] (ord : Finset V → V → List V)
    (U : Finset V) :
    ∀ (n : ℕ) (T : Finset V) (y : V) (W : List (Finset V × V) → ℝ), (∀ Γ, 0 ≤ W Γ) →
      ((SCGen.opathsUN ord n T y U).map W).sum ≤
        ∑ z ∈ U, ((SCGen.opathsN ord n T y z).map W).sum
  | 0, _, _, _, _ => by simp [SCGen.opathsUN, SCGen.opathsN]
  | n + 1, T, y, W, hW => by
    by_cases hyU : y ∈ U
    · have hL : SCGen.opathsUN ord (n + 1) T y U = [[]] := by
        simp [SCGen.opathsUN, hyU]
      rw [hL]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have hRy : ((SCGen.opathsN ord (n + 1) T y y).map W).sum = W [] := by
        simp [SCGen.opathsN]
      rw [← hRy]
      refine single_le_sum (f := fun z => ((SCGen.opathsN ord (n + 1) T y z).map W).sum)
        (fun z _ => List.sum_nonneg fun t ht => ?_) hyU
      obtain ⟨Γ, -, rfl⟩ := List.mem_map.1 ht
      exact hW Γ
    · have hL : SCGen.opathsUN ord (n + 1) T y U =
          (SCGen.kids (T.erase y) (ord T y)).flatMap
            (fun p => (SCGen.opathsUN ord n p.1 p.2 U).map (fun γ => p :: γ)) := by
        simp [SCGen.opathsUN, hyU]
      rw [hL, SCGen.sum_map_flatMap]
      have hR : ∀ z ∈ U, ((SCGen.opathsN ord (n + 1) T y z).map W).sum =
          ((SCGen.kids (T.erase y) (ord T y)).map (fun p =>
            ((SCGen.opathsN ord n p.1 p.2 z).map (fun γ => W (p :: γ))).sum)).sum := by
        intro z hz
        have hyz : y ≠ z := fun h => hyU (h ▸ hz)
        have hN : SCGen.opathsN ord (n + 1) T y z =
            (SCGen.kids (T.erase y) (ord T y)).flatMap
              (fun p => (SCGen.opathsN ord n p.1 p.2 z).map (fun γ => p :: γ)) := by
          simp [SCGen.opathsN, hyz]
        rw [hN, SCGen.sum_map_flatMap]
        refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
        rw [List.map_map]; rfl
      rw [sum_congr rfl hR, c38_col_sum_list_swap]
      refine List.sum_le_sum fun p _ => ?_
      rw [List.map_map]
      exact c38_col_opathsUN_sum_le ord U n p.1 p.2 (fun γ => W (p :: γ)) (fun γ => hW (p :: γ))

/-- Expectation of a `[0,1]`-valued function lies in `[0,1]` (`SCGenAPI.lean:47`). -/
theorem c38_col_Ef_mem {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (S : Finset V) {f : Finset V → ℝ}
    (hf : ∀ J, 0 ≤ f J ∧ f J ≤ 1) :
    0 ≤ SCGen.Ef G b S f ∧ SCGen.Ef G b S f ≤ 1 := by
  have hZ : 0 < SCGen.Zf G b S := lt_of_lt_of_le one_pos (SCGen.one_le_Zf (G := G) hb S)
  unfold SCGen.Ef
  refine ⟨div_nonneg (sum_nonneg fun J _ =>
      mul_nonneg (prod_nonneg fun v _ => hb v) (hf J).1) hZ.le, (div_le_one hZ).2 ?_⟩
  unfold SCGen.Zf
  exact sum_le_sum fun J _ => mul_le_of_le_one_right (prod_nonneg fun v _ => hb v) (hf J).2

/-- Conditional difference of a `[0,1]`-valued function has modulus at most `1` (`SCGenAPI.lean:60`). -/
theorem c38_col_abs_opDeltaF_le_one {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (R : Finset V) (v : V)
    {f : Finset V → ℝ} (hf : ∀ J, 0 ≤ f J ∧ f J ≤ 1) :
    |SCGen.opDeltaF G b R v f| ≤ 1 := by
  have h1 := c38_col_Ef_mem (G := G) hb (delN G R v) (f := fun J => f (insert v J)) (fun J => hf _)
  have h2 := c38_col_Ef_mem (G := G) hb (R.erase v) hf
  unfold SCGen.opDeltaF
  rw [abs_le]
  constructor <;> linarith

/-- Angular products are nonnegative (`SCClkRowsDefs.lean:295`). -/
theorem c38_col_angProd_nonneg {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (b : V → ℝ) :
    ∀ (Γ : List (Finset V × V)) (p0 : ℝ), 0 ≤ SCClkRows.angProd G d b p0 Γ
  | [], _ => by simp [SCClkRows.angProd]
  | q :: Γ, p0 => by
    simp only [SCClkRows.angProd]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg d) (Real.sqrt_nonneg _))
      (c38_col_angProd_nonneg G d b Γ _)

/-- Angular mass is nonnegative (`SCClkRowsDefs.lean:330`). -/
theorem c38_col_angMass_nonneg {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (b : V → ℝ) (ord : Finset V → V → List V) (T : Finset V)
    (x z : V) : 0 ≤ SCClkRows.angMass G d b ord T x z := by
  unfold SCClkRows.angMass
  refine List.sum_nonneg fun t ht => ?_
  obtain ⟨Γ, -, rfl⟩ := List.mem_map.1 ht
  exact mul_nonneg (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg d)) _)
    (c38_col_angProd_nonneg G d b Γ _)

/-- Pointwise comparison `√p₀ |opathW(Γ)| ≤ d^{-|Γ|} angProd(p₀, Γ)` (`paper/parts/hard.tex:79`). -/
theorem c38_col_sqrt_mul_abs_opathW_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) {b : V → ℝ}
    (hb : ∀ v, 0 ≤ b v) :
    ∀ (Γ : List (Finset V × V)) (p0 : ℝ), 0 ≤ p0 → p0 ≤ 1 →
      Real.sqrt p0 * |SCGen.opathW G b Γ| ≤
        ((d : ℝ)⁻¹) ^ Γ.length * SCClkRows.angProd G d b p0 Γ
  | [], p0, _, hp1 => by
    simp only [SCGen.opathW, List.map_nil, List.prod_nil, abs_one, mul_one, List.length_nil,
      pow_zero, SCClkRows.angProd]
    exact Real.sqrt_le_one.mpr hp1
  | q :: Γ, p0, hp0, _ => by
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    have hq := SCClkRows.NP.rd_occf_mem G hb q.1 q.2
    have ih := c38_col_sqrt_mul_abs_opathW_le G hd hb Γ (SCGen.occf G b q.1 q.2) hq.1 hq.2
    have hw : SCGen.opathW G b (q :: Γ) = -SCGen.occf G b q.1 q.2 * SCGen.opathW G b Γ := by
      simp [SCGen.opathW]
    rw [hw, abs_mul, abs_neg, abs_of_nonneg hq.1]
    have hL : Real.sqrt p0 * (SCGen.occf G b q.1 q.2 * |SCGen.opathW G b Γ|) =
        Real.sqrt (p0 * SCGen.occf G b q.1 q.2) *
          (Real.sqrt (SCGen.occf G b q.1 q.2) * |SCGen.opathW G b Γ|) := by
      rw [Real.sqrt_mul hp0]
      have hsq := Real.mul_self_sqrt hq.1
      calc Real.sqrt p0 * (SCGen.occf G b q.1 q.2 * |SCGen.opathW G b Γ|)
          = Real.sqrt p0 * ((Real.sqrt (SCGen.occf G b q.1 q.2) *
              Real.sqrt (SCGen.occf G b q.1 q.2)) * |SCGen.opathW G b Γ|) := by rw [hsq]
        _ = _ := by ring
    have hR : ((d : ℝ)⁻¹) ^ (q :: Γ).length * SCClkRows.angProd G d b p0 (q :: Γ) =
        Real.sqrt (p0 * SCGen.occf G b q.1 q.2) *
          (((d : ℝ)⁻¹) ^ Γ.length * SCClkRows.angProd G d b (SCGen.occf G b q.1 q.2) Γ) := by
      simp only [List.length_cons, SCClkRows.angProd, pow_succ]
      field_simp
    rw [hL, hR]
    exact mul_le_mul_of_nonneg_left ih (Real.sqrt_nonneg _)

/-- Every block site lies within `H`-distance `1` of `X` (`SCClkRowsDefs.lean:108`). -/
theorem c38_col_hardB_subset_ballX {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (l : List V) :
    hardB P l ⊆ SCClkRows.ballX P l 1 := by
  intro z hz
  obtain ⟨i, hi, hzi⟩ := L.mem_hardB.mp hz
  obtain ⟨p, hp⟩ := L.walk_of_mem_nbH hzi
  simp only [SCClkRows.ballX, mem_filter, mem_univ, true_and]
  exact ⟨i, sepRoots_subset P l hi, p.reverse, by rw [SimpleGraph.Walk.length_reverse]; exact hp⟩

/-- Positive announcement rate implies `y ∈ avail A`, model validity, and uniform lower bound (`SCClkRowsRd.lean:1459`). -/
theorem c38_col_rateJ_props {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (hd : 2 ≤ d)
    (P : DirectedProblem V d) (l : List V) {u : V → ℝ} (hu : IsHardLabel P l u)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) {k : ℕ} (hk : Real.exp (-1) ≤ (1 - ε) ^ k)
    {A : Finset V} (hA : IsReach P l A) {y : V} (hyB : y ∈ hardB P l)
    (hpos : 0 < rateJ (hardExp P l u ε) A k y) :
    y ∉ A ∧
      y ∈ (hardExp P l u ε).avail A ∧
      (hardExp P l u ε).postMean A k y =
        SCGen.occf P.GS ((hardExp P l u ε).actK k) ((hardExp P l u ε).avail A) y ∧
      SCClkRows.IsModel P l ((hardExp P l u ε).avail A) ((hardExp P l u ε).actK k) ∧
      lamc d * Real.exp (-1) / ((1 + lamc d) ^ (d + 1) + lamc d) ≤
        SCGen.occf P.GS ((hardExp P l u ε).actK k) ((hardExp P l u ε).avail A) y := by
  set M := hardExp P l u ε
  have hu_cube : u ∈ cube (SCForest.exX P l) := L.cube_of_isHardLabel hu
  have hM : M.Valid := L.hardExp_valid hd P l hu_cube hε0 hε1.le
  have hyA : y ∉ A := by
    intro h
    unfold rateJ at hpos
    rw [if_pos h] at hpos
    exact lt_irrefl 0 hpos
  have hpm_pos : 0 < M.postMean A k y := by
    unfold rateJ at hpos
    rwa [if_neg hyA] at hpos
  have hyav : y ∈ M.avail A := SCClock.ClockData.mem_avail_of_postMean_pos hM k hyA hpm_pos
  have hpm_eq : M.postMean A k y = SCGen.occf P.GS (M.actK k) (M.avail A) y := by
    rw [SCGen.occf_eq_hcOcc]
    unfold SCClock.ClockData.postMean SCClock.hcOcc
    rw [SCClock.ClockData.postE_eq_hcE hM hA.1 k]
    congr 1
    funext J
    unfold SCClock.occ
    simp [mem_union, hyA]
  have hb0 : ∀ v, 0 ≤ M.actK k v := SCClock.ClockData.actK_nonneg hM k
  have hbl : ∀ v, M.actK k v ≤ lamc d := by
    intro v
    unfold SCClock.ClockData.actK
    have hlv := L.labAct_nonneg_le hd hu_cube v
    split_ifs
    · have hpow : (1 - ε) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      exact (mul_le_of_le_one_right hlv.1 hpow).trans hlv.2
    · exact hlv.2
  have hModel : SCClkRows.IsModel P l (M.avail A) (M.actK k) :=
    ⟨fun v hv => (SCClock.ClockData.mem_avail.mp hv).1, fun v => ⟨hb0 v, hbl v⟩⟩
  have hact_pos : 0 < M.actK k y := by
    rw [hpm_eq, SCGen.occf_eq_hcOcc, SCClock.hcOcc_eq hb0 hyav] at hpm_pos
    refine lt_of_le_of_ne (hb0 y) ?_
    intro h0
    rw [← h0, zero_mul, zero_div] at hpm_pos
    exact lt_irrefl 0 hpm_pos
  have hact_val : M.actK k y = labAct P l u y * (1 - ε) ^ k := by
    unfold SCClock.ClockData.actK
    simp [M, hyB]
  have hlab : labAct P l u y = lamc d := by
    rcases L.labAct_hard hu y with h | h
    · exact h
    · rw [hact_val, h, zero_mul] at hact_pos
      exact absurd hact_pos (lt_irrefl 0)
  have hact_lb : lamc d * Real.exp (-1) ≤ M.actK k y := by
    rw [hact_val, hlab]
    exact mul_le_mul_of_nonneg_left hk (lamc_pos hd).le
  have hKpos : (0 : ℝ) < (1 + lamc d) ^ (d + 1) + lamc d := by
    have := lamc_pos hd
    positivity
  have hocc_lb : lamc d * Real.exp (-1) / ((1 + lamc d) ^ (d + 1) + lamc d) ≤
      SCGen.occf P.GS (M.actK k) (M.avail A) y := by
    rw [SCGen.occf_eq_hcOcc]
    refine le_trans (div_le_div_of_nonneg_right hact_lb hKpos.le) ?_
    exact SCClkRows.NP.rd_occ_lower P.GS P.GS_degree_le hb0 hbl hyav
  exact ⟨hyA, hyav, hpm_eq, hModel, hocc_lb⟩

/-- Per-entry jump bound by the block's angular mass (`sngenFinal.lean:423`, `paper/parts/hard.tex:73`). -/
theorem c38_col_jumpJ_le {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (hd : 2 ≤ d)
    (P : DirectedProblem V d) (l : List V) {u : V → ℝ} (hu : IsHardLabel P l u)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) {k : ℕ} (hk : Real.exp (-1) ≤ (1 - ε) ^ k)
    {A : Finset V} (hA : IsReach P l A) {y : V} (hyB : y ∈ hardB P l)
    (hpos : 0 < rateJ (hardExp P l u ε) A k y) {ord : Finset V → V → List V}
    (hord : SCGen.IsSlotOrder P.GS ord) (i : V) (ρ : Finset V) :
    |jumpJ (hardExp P l u ε) (SCClkRows.nbH P l) A k i ρ y| ≤
      (Real.sqrt (lamc d * Real.exp (-1) / ((1 + lamc d) ^ (d + 1) + lamc d)))⁻¹ *
        ∑ z ∈ SCClkRows.nbH P l i,
          SCClkRows.angMass P.GS d ((hardExp P l u ε).actK k) ord ((hardExp P l u ε).avail A) y z := by
  set M := hardExp P l u ε
  set T := M.avail A
  set b := M.actK k
  set Bi := SCClkRows.nbH P l i
  set c₁ := lamc d * Real.exp (-1) / ((1 + lamc d) ^ (d + 1) + lamc d)
  have hc₁_pos : 0 < c₁ := by have := lamc_pos hd; positivity
  have hu_cube : u ∈ cube (SCForest.exX P l) := L.cube_of_isHardLabel hu
  have hM : M.Valid := L.hardExp_valid hd P l hu_cube hε0 hε1.le
  obtain ⟨hyA, hyT, hpm_eq, hModel, hocc_lb⟩ := c38_col_rateJ_props hd P l hu hε0 hε1 hk hA hyB hpos
  have hb0 : ∀ v, 0 ≤ b v := fun v => (hModel.2 v).1
  set p0 := SCGen.occf P.GS b T y
  have hp0_mem := SCClkRows.NP.rd_occf_mem P.GS hb0 T y
  have hp0_pos : 0 < p0 := lt_of_lt_of_le hc₁_pos hocc_lb
  set g : Finset V → ℝ := fun J => patInd Bi ρ (A ∪ J)
  have hg01 : ∀ J, 0 ≤ g J ∧ g J ≤ 1 := by
    intro J; unfold g patInd; split_ifs <;> norm_num
  have hgU : ∀ J, g J = g (J ∩ Bi) := by
    intro J
    unfold g patInd
    have hset : (A ∪ J) ∩ Bi = (A ∪ (J ∩ Bi)) ∩ Bi := by
      ext x
      simp only [mem_inter, mem_union]
      tauto
    rw [hset]
  have hZ : ∀ R ⊆ T, SCGen.Zf P.GS b R ≠ 0 := fun R _ =>
    (lt_of_lt_of_le one_pos (SCGen.one_le_Zf (G := P.GS) hb0 R)).ne'
  -- `p0 * jumpJ = covFf P.GS b T y g`
  have hcov : p0 * jumpJ M (SCClkRows.nbH P l) A k i ρ y = SCGen.covFf P.GS b T y g := by
    unfold jumpJ
    rw [if_pos hpos]
    unfold patM
    rw [← hpm_eq, mul_sub, ← SCClock.ClockData.postE_pin hM hA.1 k hyA (patInd Bi ρ)]
    rw [SCGen.covFf_eq_hcCov]
    unfold SCClock.hcCov SCClock.ClockData.postMean
    rw [SCClock.ClockData.postE_eq_hcE hM hA.1 k, SCClock.ClockData.postE_eq_hcE hM hA.1 k,
      SCClock.ClockData.postE_eq_hcE hM hA.1 k]
    have hocc : ∀ J, SCClock.occ y (A ∪ J) = SCClock.occ y J := by
      intro J; unfold SCClock.occ; simp [mem_union, hyA]
    simp only [hocc]
    rfl
  -- apply `SCGen.op_cov_fun` and cancel `p0 > 0`
  have hop := SCGen.op_cov_fun (G := P.GS) b hord hyT g hgU hZ
  have hjump_eq : jumpJ M (SCClkRows.nbH P l) A k i ρ y = (1 - p0) *
      ((SCGen.opathsU ord T y Bi).map (fun Γ =>
        SCGen.opathW P.GS b Γ *
          SCGen.opDeltaF P.GS b (SCGen.opEnd (T, y) Γ).1 (SCGen.opEnd (T, y) Γ).2 g)).sum := by
    rw [hop] at hcov
    unfold SCGen.varf at hcov
    have : p0 * jumpJ M (SCClkRows.nbH P l) A k i ρ y =
        p0 * ((1 - p0) * ((SCGen.opathsU ord T y Bi).map (fun Γ =>
          SCGen.opathW P.GS b Γ *
            SCGen.opDeltaF P.GS b (SCGen.opEnd (T, y) Γ).1 (SCGen.opEnd (T, y) Γ).2 g)).sum) := by
      calc p0 * jumpJ M (SCClkRows.nbH P l) A k i ρ y
          = p0 * (1 - p0) * ((SCGen.opathsU ord T y Bi).map (fun Γ =>
              SCGen.opathW P.GS b Γ *
                SCGen.opDeltaF P.GS b (SCGen.opEnd (T, y) Γ).1 (SCGen.opEnd (T, y) Γ).2 g)).sum := hcov
        _ = _ := by ring
    exact mul_left_cancel₀ hp0_pos.ne' this
  -- bound `|jumpJ|` by the stopped-path absolute weight sum
  have hstep1 : |jumpJ M (SCClkRows.nbH P l) A k i ρ y| ≤
      ((SCGen.opathsU ord T y Bi).map (fun Γ => |SCGen.opathW P.GS b Γ|)).sum := by
    rw [hjump_eq, abs_mul, abs_of_nonneg (by linarith [hp0_mem.2])]
    have h1 : 1 - p0 ≤ 1 := by linarith [hp0_mem.1]
    calc (1 - p0) * |((SCGen.opathsU ord T y Bi).map (fun Γ =>
            SCGen.opathW P.GS b Γ *
              SCGen.opDeltaF P.GS b (SCGen.opEnd (T, y) Γ).1 (SCGen.opEnd (T, y) Γ).2 g)).sum|
        ≤ 1 * ((SCGen.opathsU ord T y Bi).map (fun Γ =>
            |SCGen.opathW P.GS b Γ *
              SCGen.opDeltaF P.GS b (SCGen.opEnd (T, y) Γ).1 (SCGen.opEnd (T, y) Γ).2 g|)).sum :=
          mul_le_mul h1 (c38_col_list_abs_sum_le _ _) (abs_nonneg _) zero_le_one
      _ = ((SCGen.opathsU ord T y Bi).map (fun Γ =>
            |SCGen.opathW P.GS b Γ *
              SCGen.opDeltaF P.GS b (SCGen.opEnd (T, y) Γ).1 (SCGen.opEnd (T, y) Γ).2 g|)).sum :=
          one_mul _
      _ ≤ ((SCGen.opathsU ord T y Bi).map (fun Γ => |SCGen.opathW P.GS b Γ|)).sum := by
          refine List.sum_le_sum fun Γ _ => ?_
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _)
            (c38_col_abs_opDeltaF_le_one hb0 _ _ hg01)
  -- bound stopped paths by `∑ z ∈ Bi, opaths ord T y z`
  have hstep2 : ((SCGen.opathsU ord T y Bi).map (fun Γ => |SCGen.opathW P.GS b Γ|)).sum ≤
      ∑ z ∈ Bi, ((SCGen.opaths ord T y z).map (fun Γ => |SCGen.opathW P.GS b Γ|)).sum :=
    c38_col_opathsUN_sum_le ord Bi (T.card + 1) T y (fun Γ => |SCGen.opathW P.GS b Γ|)
      (fun _ => abs_nonneg _)
  -- compare each `z ∈ Bi` with `angMass`
  have hsqc_pos : 0 < Real.sqrt c₁ := Real.sqrt_pos.mpr hc₁_pos
  have hsqp_pos : 0 < Real.sqrt p0 := Real.sqrt_pos.mpr hp0_pos
  have hsq_le : Real.sqrt c₁ ≤ Real.sqrt p0 := Real.sqrt_le_sqrt hocc_lb
  have hstep3 : ∑ z ∈ Bi, ((SCGen.opaths ord T y z).map (fun Γ => |SCGen.opathW P.GS b Γ|)).sum ≤
      (Real.sqrt c₁)⁻¹ * ∑ z ∈ Bi, SCClkRows.angMass P.GS d b ord T y z := by
    rw [mul_sum]
    refine sum_le_sum fun z _ => ?_
    have hmul : Real.sqrt p0 * ((SCGen.opaths ord T y z).map (fun Γ => |SCGen.opathW P.GS b Γ|)).sum ≤
        SCClkRows.angMass P.GS d b ord T y z := by
      rw [← List.sum_map_mul_left]
      unfold SCClkRows.angMass
      exact List.sum_le_sum fun Γ _ =>
        c38_col_sqrt_mul_abs_opathW_le P.GS hd hb0 Γ p0 hp0_mem.1 hp0_mem.2
    have hdiv : ((SCGen.opaths ord T y z).map (fun Γ => |SCGen.opathW P.GS b Γ|)).sum ≤
        (Real.sqrt p0)⁻¹ * SCClkRows.angMass P.GS d b ord T y z := by
      rw [inv_mul_eq_div, le_div_iff₀' hsqp_pos]
      exact hmul
    have hinv : (Real.sqrt p0)⁻¹ ≤ (Real.sqrt c₁)⁻¹ := inv_anti₀ hsqc_pos hsq_le
    exact hdiv.trans (mul_le_mul_of_nonneg_right hinv (c38_col_angMass_nonneg P.GS d b ord T y z))
  exact hstep1.trans (hstep2.trans hstep3)

end aux

/-- Core proof of `C38ColStmt d` from `DescMassStmt d` (`SCClkHardNodes.lean:118`, `paper/parts/hard.tex:73`). -/
theorem c38_col_main {d : ℕ} (hd : 2 ≤ d) (hdesc : SCClkRows.DescMassStmt d) : C38ColStmt d := by
  obtain ⟨Cd, hCd, hDM⟩ := hdesc 1
  set c₁ := lamc d * Real.exp (-1) / ((1 + lamc d) ^ (d + 1) + lamc d)
  have hc₁_pos : 0 < c₁ := by have := lamc_pos hd; positivity
  refine ⟨(2 : ℝ) ^ (d + 2) * (Real.sqrt c₁)⁻¹ * Cd, by positivity, ?_⟩
  intro V _ _ P t w hlive u hu ε hε0 hε1 k hk A hA y hyB
  set l := SCGreen.barePath P w
  set M := hardExp P l u ε
  by_cases hpos : 0 < rateJ M A k y
  · obtain ⟨-, hyT, -, hModel, -⟩ := c38_col_rateJ_props hd P l hu hε0 hε1 hk hA hyB hpos
    obtain ⟨ord, hord⟩ : ∃ ord : Finset V → V → List V, SCGen.IsSlotOrder P.GS ord :=
      ⟨_, SCGen.isSlotOrder_canon⟩
    have hblk : ∀ i ∈ sepRoots P l,
        ∑ ρ ∈ (SCClkRows.nbH P l i).powerset, |jumpJ M (SCClkRows.nbH P l) A k i ρ y| ≤
          (2 : ℝ) ^ (d + 2) * (Real.sqrt c₁)⁻¹ *
            ∑ z ∈ SCClkRows.nbH P l i,
              SCClkRows.angMass P.GS d (M.actK k) ord (M.avail A) y z := by
      intro i _
      set Bi := SCClkRows.nbH P l i
      have hsum_nn : 0 ≤ ∑ z ∈ Bi, SCClkRows.angMass P.GS d (M.actK k) ord (M.avail A) y z :=
        sum_nonneg fun z _ => c38_col_angMass_nonneg P.GS d (M.actK k) ord (M.avail A) y z
      have hcard : (Bi.powerset.card : ℝ) ≤ (2 : ℝ) ^ (d + 2) := by
        rw [card_powerset]
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) (L.card_nbH_le P l i)
      calc ∑ ρ ∈ Bi.powerset, |jumpJ M (SCClkRows.nbH P l) A k i ρ y|
          ≤ ∑ _ρ ∈ Bi.powerset, (Real.sqrt c₁)⁻¹ *
              ∑ z ∈ Bi, SCClkRows.angMass P.GS d (M.actK k) ord (M.avail A) y z :=
            sum_le_sum fun ρ _ => c38_col_jumpJ_le hd P l hu hε0 hε1 hk hA hyB hpos hord i ρ
        _ = (Bi.powerset.card : ℝ) * ((Real.sqrt c₁)⁻¹ *
              ∑ z ∈ Bi, SCClkRows.angMass P.GS d (M.actK k) ord (M.avail A) y z) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ (2 : ℝ) ^ (d + 2) * ((Real.sqrt c₁)⁻¹ *
              ∑ z ∈ Bi, SCClkRows.angMass P.GS d (M.actK k) ord (M.avail A) y z) :=
            mul_le_mul_of_nonneg_right hcard (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) hsum_nn)
        _ = (2 : ℝ) ^ (d + 2) * (Real.sqrt c₁)⁻¹ *
              ∑ z ∈ Bi, SCClkRows.angMass P.GS d (M.actK k) ord (M.avail A) y z := by ring
    have hdisj : ∑ i ∈ sepRoots P l,
        ∑ z ∈ SCClkRows.nbH P l i,
          SCClkRows.angMass P.GS d (M.actK k) ord (M.avail A) y z =
        ∑ z ∈ hardB P l,
          SCClkRows.angMass P.GS d (M.actK k) ord (M.avail A) y z := by
      unfold hardB
      exact (sum_biUnion (L.pairwiseDisjoint_nbH P l)).symm
    have hball : ∑ z ∈ hardB P l,
        SCClkRows.angMass P.GS d (M.actK k) ord (M.avail A) y z ≤
        ∑ z ∈ SCClkRows.ballX P l 1,
          SCClkRows.angMass P.GS d (M.actK k) ord (M.avail A) y z :=
      sum_le_sum_of_subset_of_nonneg (c38_col_hardB_subset_ballX P l)
        (fun z _ _ => c38_col_angMass_nonneg P.GS d (M.actK k) ord (M.avail A) y z)
    have hdm := hDM V P t w hlive (M.avail A) (M.actK k) hModel ord hord y hyT
    calc ∑ i ∈ sepRoots P l, ∑ ρ ∈ (SCClkRows.nbH P l i).powerset,
          |jumpJ M (SCClkRows.nbH P l) A k i ρ y|
        ≤ ∑ i ∈ sepRoots P l, (2 : ℝ) ^ (d + 2) * (Real.sqrt c₁)⁻¹ *
            ∑ z ∈ SCClkRows.nbH P l i,
              SCClkRows.angMass P.GS d (M.actK k) ord (M.avail A) y z :=
          sum_le_sum hblk
      _ = (2 : ℝ) ^ (d + 2) * (Real.sqrt c₁)⁻¹ *
            ∑ i ∈ sepRoots P l, ∑ z ∈ SCClkRows.nbH P l i,
              SCClkRows.angMass P.GS d (M.actK k) ord (M.avail A) y z := by rw [← mul_sum]
      _ = (2 : ℝ) ^ (d + 2) * (Real.sqrt c₁)⁻¹ *
            ∑ z ∈ hardB P l,
              SCClkRows.angMass P.GS d (M.actK k) ord (M.avail A) y z := by rw [hdisj]
      _ ≤ (2 : ℝ) ^ (d + 2) * (Real.sqrt c₁)⁻¹ * Cd :=
          mul_le_mul_of_nonneg_left (hball.trans hdm) (by positivity)
  · have hzero : ∀ i ∈ sepRoots P l, ∀ ρ ∈ (SCClkRows.nbH P l i).powerset,
        |jumpJ M (SCClkRows.nbH P l) A k i ρ y| = 0 := fun i _ ρ _ => by
      unfold jumpJ; rw [if_neg hpos, abs_zero]
    rw [sum_eq_zero fun i hi => sum_eq_zero fun ρ hρ => hzero i hi ρ hρ]
    positivity

set_option linter.unusedVariables false in
/-- Frozen node `c38_col` in round-1 `PlanSig` signature (`SCCLKHARD-design.md:522`). -/
theorem c38_col {d : ℕ} (hd : 2 ≤ d) (hsum : SCClkRows.CovSumStmt d)
    (hdesc : SCClkRows.DescMassStmt d) (H_rate_lb : _root_.CritFPTAS.SCClkHard.RateLBStmt d) :
    C38ColStmt d :=
  c38_col_main hd hdesc

end N

set_option linter.unusedVariables false in
/-- **c38_col** (`SCClkHardNodes.lean:118`, `paper/parts/hard.tex:73`). -/
theorem c38_col_proof {d : ℕ} (hd : 2 ≤ d) (hsum : SCClkRows.CovSumStmt d)
    (hdesc : SCClkRows.DescMassStmt d) : C38ColStmt d :=
  N.c38_col_main hd hdesc

end SCClkHard
end CritFPTAS
