import CritFPTAS.SCScoresN_ma_taylor
import CritFPTAS.SCScoresN_s_max
import CritFPTAS.SCScoresN_s_compare
import CritFPTAS.SCScoresN_s_deriv
import CritFPTAS.SCScoresN_q_sq
import CritFPTAS.SCClkHardN_b10
import CritFPTAS.SCScoresN_lab_repr
import CritFPTAS.SCScoresN_lab_pos
import CritFPTAS.SCScoresN_lab_score
import CritFPTAS.SCClkHardN_lab_hess_eq
import CritFPTAS.SCScoresN_lab_hess_row
import CritFPTAS.SCClkHardN_lab_rj
import CritFPTAS.SCClkHardN_c36
import CritFPTAS.SCClkHardN_unbiased
import CritFPTAS.SCClkHardN_mean_pi
import CritFPTAS.SCClkHardN_fhat_bound
import CritFPTAS.SCClkHardN_tensor
import CritFPTAS.SCClkHardN_holder_renyi
import CritFPTAS.SCClkHardN_c39_fixed_of_nodes
import CritFPTAS.SCClkHardN_rate_lb
import CritFPTAS.SCClkHardN_rate_cmp
import CritFPTAS.SCClkHardN_c38_bar
import CritFPTAS.SCClkHardN_c38_row
import CritFPTAS.SCClkHardN_c38_col
import CritFPTAS.SCClkHardN_c38_hs_diag
import CritFPTAS.SCClkHardN_c38_hs_off
import CritFPTAS.SCClkHardN_c37_gen
import CritFPTAS.SCClkHardN_c37_quiet
import CritFPTAS.SCClkHardN_c37_ann
import CritFPTAS.SCClkHardN_c37_multi
import CritFPTAS.SCClkHardN_c37_iter
import CritFPTAS.SCClkHardN_nonsep_count
import CritFPTAS.SCScoresSubDefs
import CritFPTAS.SCClkHardAsm
import CritFPTAS.scclkrowsFinal

/-!
# scclkhard: final assembly (`SCClkHardFinal.lean`, `reports/SCCLKHARD-design.md` §11.5)

Restates every frozen node (`SCScoresSubNodes.lean`, `SCScoresNodes.lean`, `SCClkHardNodes.lean`,
`SCClkHardSubNodes.lean`) and target (`SCScores.lean`, `SCClkHard.lean`, plus `nonsep_count` and
the `_root` interface-discharged exports) verbatim in namespaces `SCScores.F` and `SCClkHard.F`.
Each node is proved from its compiled node proof module (with `c38_hs`, `c37_expand` by the glue
of `SCClkHardSubDefs.lean`, and `ma_b9` via private helpers adapted from `SCScoresN_ma_b9.lean`,
which has a 1-line compile error at line 55 and is not modified here). Never imports a skeleton.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace CritFPTAS
namespace SCScores
namespace F

open Finset

/-- Frozen node `ma_taylor` (`SCScoresSubNodes.lean:22`). -/
theorem ma_taylor : MATaylorStmt :=
  N.ma_taylor

/-- Frozen node `s_max` (`SCScoresNodes.lean:31`). -/
theorem s_max : SMaxStmt :=
  N.s_max _root_.CritFPTAS.SCScores.F.ma_taylor

/-- Frozen node `s_compare` (`SCScoresNodes.lean:38`). -/
theorem s_compare : SCompareStmt :=
  N.s_compare _root_.CritFPTAS.SCScores.F.s_max _root_.CritFPTAS.SCScores.F.ma_taylor

/-- Frozen node `s_deriv` (`SCScoresNodes.lean:46`). -/
theorem s_deriv : SDerivStmt :=
  N.s_deriv _root_.CritFPTAS.SCScores.F.s_max

/-- Frozen node `q_sq` (`SCScoresNodes.lean:51`). -/
theorem q_sq : QSqStmt :=
  N.q_sq _root_.CritFPTAS.SCScores.F.s_max _root_.CritFPTAS.SCScores.F.s_compare
    _root_.CritFPTAS.SCScores.F.ma_taylor

/-- Frozen node `b10` (`SCScoresNodes.lean:60`). -/
theorem b10 : B10Stmt :=
  N.b10 _root_.CritFPTAS.SCScores.F.s_max _root_.CritFPTAS.SCScores.F.s_compare
    _root_.CritFPTAS.SCScores.F.q_sq _root_.CritFPTAS.SCScores.F.ma_taylor

section ma_b9_aux

variable {ι : Type*} [DecidableEq ι]

private theorem ma_b9_sum_bernW (X : Finset ι) (ub : ι → ℝ) :
    ∑ U ∈ X.powerset, bernW X ub U = 1 := by
  have h := Finset.prod_add ub (fun i => 1 - ub i) X
  have h1 : ∏ i ∈ X, (ub i + (1 - ub i)) = 1 := by simp
  unfold bernW
  exact h.symm.trans h1

private theorem ma_b9_bernW_nonneg {X : Finset ι} {ub : ι → ℝ} (hub : ub ∈ cube X) {U : Finset ι}
    (hU : U ⊆ X) : 0 ≤ bernW X ub U := by
  unfold bernW
  refine mul_nonneg (prod_nonneg fun i hi => (hub i (hU hi)).1) (prod_nonneg fun i hi => ?_)
  have := (hub i (mem_sdiff.1 hi).1).2
  linarith

private theorem ma_b9_bernW_split (X : Finset ι) (ub : ι → ℝ) {j : ι} (hj : j ∈ X)
    {V : Finset ι} (hjV : j ∉ V) :
    bernW X ub V = (1 - ub j) * ((∏ i ∈ V, ub i) * ∏ i ∈ X \ insert j V, (1 - ub i)) ∧
      bernW X ub (insert j V) =
        ub j * ((∏ i ∈ V, ub i) * ∏ i ∈ X \ insert j V, (1 - ub i)) := by
  have hset : X \ V = insert j (X \ insert j V) := by
    ext x
    by_cases h : x = j
    · subst h; simp [hj, hjV]
    · simp [h]
  have hj' : j ∉ X \ insert j V := by simp
  refine ⟨?_, ?_⟩
  · unfold bernW; rw [hset, prod_insert hj']; ring
  · unfold bernW; rw [prod_insert hjV]; ring

private theorem ma_b9_pair (X : Finset ι) (ub : ι → ℝ) {j : ι} (hj : j ∈ X)
    (g : Finset ι → ℝ) :
    ∑ U ∈ X.powerset, bernW X ub U * ((indL U j - ub j) * g U) =
      ∑ V ∈ (X.erase j).powerset, bernW X ub V * (ub j * (g (insert j V) - g V)) := by
  have hnot : j ∉ X.erase j := Finset.notMem_erase j X
  rw [show X.powerset = (insert j (X.erase j)).powerset by rw [insert_erase hj],
    sum_powerset_insert hnot, ← sum_add_distrib]
  refine sum_congr rfl fun V hV => ?_
  have hjV : j ∉ V := fun h => hnot (mem_powerset.1 hV h)
  obtain ⟨h1, h2⟩ := ma_b9_bernW_split X ub hj hjV
  have hi1 : indL V j = 0 := by simp [indL, hjV]
  have hi2 : indL (insert j V) j = 1 := by simp [indL]
  rw [h2, hi1, hi2, h1]
  ring

private theorem ma_b9_indL_mem (X U : Finset ι) : indL U ∈ cube X := by
  intro i _
  unfold indL
  split_ifs <;> norm_num

private theorem ma_b9_path_update (ub : ι → ℝ) {V : Finset ι} {j : ι} (hjV : j ∉ V) (t : ℝ) :
    Function.update (ub + t • (indL V - ub)) j (ub j + t * (1 - ub j)) =
      ub + t • (indL (insert j V) - ub) := by
  funext i
  by_cases h : i = j
  · subst h; simp [indL]
  · simp [indL, h]

private theorem ma_b9_abs_exp_sub_one (x : ℝ) : |Real.exp x - 1| ≤ |x| * Real.exp |x| := by
  rcases le_total 0 x with hx | hx
  · have h1 : 1 ≤ Real.exp x := Real.one_le_exp hx
    rw [abs_of_nonneg (by linarith), abs_of_nonneg hx]
    have h2 := Real.add_one_le_exp (-x)
    have h3 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos x]
  · have h1 : Real.exp x ≤ 1 := by
      have := Real.exp_le_exp.2 hx
      rwa [Real.exp_zero] at this
    rw [abs_of_nonpos (by linarith), abs_of_nonpos hx]
    have h2 := Real.add_one_le_exp x
    have h3 : 1 ≤ Real.exp (-x) := Real.one_le_exp (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left h3 (neg_nonneg.2 hx)]

private theorem ma_b9_diff_le {a S S' D D' Q Cb Cq : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hCb : 0 ≤ Cb) (hQ : Q ≤ Cq) (h1 : |S' - S| + |D| ≤ Cb * Q) (h2 : |D' - D| ≤ Cb * Q ^ 2) :
    Real.exp (a * S') * D' - Real.exp (a * S) * D ≤
      Real.exp (Cb * Cq) * Cb * (1 + Cb) * Q ^ 2 * Real.exp (a * S) := by
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = a * (S' - S) := ⟨_, rfl⟩
  have hE : Real.exp (a * S') = Real.exp (a * S) * Real.exp δ := by
    rw [← Real.exp_add, hδ]; congr 1; ring
  have hS : |S' - S| ≤ Cb * Q := by linarith [abs_nonneg D]
  have hD : |D| ≤ Cb * Q := by linarith [abs_nonneg (S' - S)]
  have hδabs : |δ| ≤ Cb * Q := by
    rw [hδ, abs_mul, abs_of_nonneg ha0]
    calc a * |S' - S| ≤ 1 * |S' - S| := mul_le_mul_of_nonneg_right ha1 (abs_nonneg _)
      _ ≤ Cb * Q := by linarith
  have hM : Cb * Q ≤ Cb * Cq := mul_le_mul_of_nonneg_left hQ hCb
  have hexpδ : Real.exp δ ≤ Real.exp (Cb * Cq) :=
    Real.exp_le_exp.2 (by linarith [le_abs_self δ])
  have hexpabs : Real.exp |δ| ≤ Real.exp (Cb * Cq) := Real.exp_le_exp.2 (by linarith)
  have hCQ : 0 ≤ Cb * Q := le_trans (abs_nonneg _) hD
  have t1 : Real.exp δ * (D' - D) ≤ Real.exp (Cb * Cq) * (Cb * Q ^ 2) := by
    calc Real.exp δ * (D' - D) ≤ Real.exp δ * |D' - D| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos δ).le
      _ ≤ Real.exp (Cb * Cq) * (Cb * Q ^ 2) :=
          mul_le_mul hexpδ h2 (abs_nonneg _) (Real.exp_pos _).le
  have t2 : (Real.exp δ - 1) * D ≤ (Cb * Q * Real.exp (Cb * Cq)) * (Cb * Q) := by
    calc (Real.exp δ - 1) * D ≤ |(Real.exp δ - 1) * D| := le_abs_self _
      _ = |Real.exp δ - 1| * |D| := abs_mul _ _
      _ ≤ (|δ| * Real.exp |δ|) * |D| :=
          mul_le_mul_of_nonneg_right (ma_b9_abs_exp_sub_one δ) (abs_nonneg _)
      _ ≤ (Cb * Q * Real.exp (Cb * Cq)) * (Cb * Q) := by
          apply mul_le_mul _ hD (abs_nonneg _) (mul_nonneg hCQ (Real.exp_pos _).le)
          exact mul_le_mul hδabs hexpabs (Real.exp_pos _).le hCQ
  have hES : 0 ≤ Real.exp (a * S) := (Real.exp_pos _).le
  calc Real.exp (a * S') * D' - Real.exp (a * S) * D
      = Real.exp (a * S) * (Real.exp δ * (D' - D) + (Real.exp δ - 1) * D) := by rw [hE]; ring
    _ ≤ Real.exp (a * S) * (Real.exp (Cb * Cq) * (Cb * Q ^ 2) +
          (Cb * Q * Real.exp (Cb * Cq)) * (Cb * Q)) :=
        mul_le_mul_of_nonneg_left (add_le_add t1 t2) hES
    _ = Real.exp (Cb * Cq) * Cb * (1 + Cb) * Q ^ 2 * Real.exp (a * S) := by ring

private theorem ma_b9_antitone {f f' : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt f (f' t) (Set.Icc 0 1) t)
    (hf' : ∀ t ∈ Set.Icc (0 : ℝ) 1, f' t ≤ 0) : f 1 ≤ f 0 := by
  have hcont : ContinuousOn f (Set.Icc 0 1) := fun t ht => (hf t ht).continuousWithinAt
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0 : ℝ) 1) hcont
    (fun t ht => by
      rw [interior_Icc] at ht ⊢
      exact (hf t (Set.Ioo_subset_Icc_self ht)).mono Set.Ioo_subset_Icc_self)
    (fun t ht => by
      rw [interior_Icc] at ht
      exact hf' t (Set.Ioo_subset_Icc_self ht))
  exact hanti ⟨le_refl 0, zero_le_one⟩ ⟨zero_le_one, le_refl 1⟩ zero_le_one

private theorem ma_b9_hasDeriv_sum {κ : Type*} (s : Finset κ) (w : κ → ℝ) (K t : ℝ)
    (f : κ → ℝ → ℝ) (f' : κ → ℝ)
    (hf : ∀ U ∈ s, HasDerivWithinAt (f U) (f' U) (Set.Icc 0 1) t) :
    HasDerivWithinAt (fun x => ∑ U ∈ s, w U * Real.exp (Real.exp (-K * x) * f U x))
      (∑ U ∈ s, w U * (Real.exp (Real.exp (-K * t) * f U t) *
        (Real.exp (-K * t) * (-K * 1) * f U t + Real.exp (-K * t) * f' U))) (Set.Icc 0 1) t := by
  apply HasDerivWithinAt.fun_sum
  intro U hU
  have ha : HasDerivWithinAt (fun x => Real.exp (-K * x)) (Real.exp (-K * t) * (-K * 1))
      (Set.Icc 0 1) t :=
    ((hasDerivAt_id' t).const_mul (-K)).exp.hasDerivWithinAt
  exact ((ha.fun_mul (hf U hU)).exp).const_mul (w U)

private theorem ma_b9_key (X : Finset ι) {ub : ι → ℝ} (hub : ub ∈ cube X) (a R Kb Cq : ℝ)
    (Sv : Finset ι → ℝ) (Dv Qv : ι → Finset ι → ℝ) (hKb : 0 ≤ Kb)
    (hb : ∀ j ∈ X, ∀ V ⊆ X.erase j, Real.exp (a * Sv (insert j V)) * Dv j (insert j V) -
        Real.exp (a * Sv V) * Dv j V ≤ Kb * Qv j V ^ 2 * Real.exp (a * Sv V))
    (hq : ∀ V ⊆ X, ∑ j ∈ X, Qv j V ^ 2 ≤ Cq * (R + Sv V)) :
    ∑ U ∈ X.powerset, bernW X ub U *
        (Real.exp (a * Sv U) * ∑ j ∈ X, (indL U j - ub j) * Dv j U) ≤
      Kb * Cq * ∑ U ∈ X.powerset, bernW X ub U * (Real.exp (a * Sv U) * (R + Sv U)) := by
  have hL : ∑ U ∈ X.powerset, bernW X ub U *
        (Real.exp (a * Sv U) * ∑ j ∈ X, (indL U j - ub j) * Dv j U) =
      ∑ j ∈ X, ∑ U ∈ X.powerset,
        bernW X ub U * ((indL U j - ub j) * (Real.exp (a * Sv U) * Dv j U)) := by
    rw [Finset.sum_comm (s := X)]
    refine sum_congr rfl fun U _ => ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    ring
  have hj : ∀ j ∈ X, ∑ U ∈ X.powerset,
        bernW X ub U * ((indL U j - ub j) * (Real.exp (a * Sv U) * Dv j U)) ≤
      ∑ V ∈ X.powerset, bernW X ub V * (Kb * Qv j V ^ 2 * Real.exp (a * Sv V)) := by
    intro j hjX
    rw [ma_b9_pair X ub hjX (fun U => Real.exp (a * Sv U) * Dv j U)]
    have hsub : (X.erase j).powerset ⊆ X.powerset := powerset_mono.2 (erase_subset j X)
    calc ∑ V ∈ (X.erase j).powerset, bernW X ub V * (ub j *
            (Real.exp (a * Sv (insert j V)) * Dv j (insert j V) - Real.exp (a * Sv V) * Dv j V))
        ≤ ∑ V ∈ (X.erase j).powerset, bernW X ub V * (Kb * Qv j V ^ 2 * Real.exp (a * Sv V)) := by
          refine sum_le_sum fun V hV => ?_
          have hVX : V ⊆ X := (mem_powerset.1 hV).trans (erase_subset j X)
          refine mul_le_mul_of_nonneg_left ?_ (ma_b9_bernW_nonneg hub hVX)
          have hbV := hb j hjX V (mem_powerset.1 hV)
          have hnn : 0 ≤ Kb * Qv j V ^ 2 * Real.exp (a * Sv V) :=
            mul_nonneg (mul_nonneg hKb (sq_nonneg _)) (Real.exp_pos _).le
          obtain ⟨u0, u1⟩ := hub j hjX
          calc ub j * (Real.exp (a * Sv (insert j V)) * Dv j (insert j V) -
                Real.exp (a * Sv V) * Dv j V)
              ≤ ub j * (Kb * Qv j V ^ 2 * Real.exp (a * Sv V)) :=
                mul_le_mul_of_nonneg_left hbV u0
            _ ≤ 1 * (Kb * Qv j V ^ 2 * Real.exp (a * Sv V)) :=
                mul_le_mul_of_nonneg_right u1 hnn
            _ = Kb * Qv j V ^ 2 * Real.exp (a * Sv V) := one_mul _
      _ ≤ ∑ V ∈ X.powerset, bernW X ub V * (Kb * Qv j V ^ 2 * Real.exp (a * Sv V)) := by
          refine sum_le_sum_of_subset_of_nonneg hsub fun V hV _ => ?_
          exact mul_nonneg (ma_b9_bernW_nonneg hub (mem_powerset.1 hV))
            (mul_nonneg (mul_nonneg hKb (sq_nonneg _)) (Real.exp_pos _).le)
  rw [hL]
  calc ∑ j ∈ X, ∑ U ∈ X.powerset,
          bernW X ub U * ((indL U j - ub j) * (Real.exp (a * Sv U) * Dv j U))
      ≤ ∑ j ∈ X, ∑ V ∈ X.powerset, bernW X ub V * (Kb * Qv j V ^ 2 * Real.exp (a * Sv V)) :=
        sum_le_sum hj
    _ = ∑ V ∈ X.powerset, bernW X ub V * Kb * Real.exp (a * Sv V) * ∑ j ∈ X, Qv j V ^ 2 := by
        rw [Finset.sum_comm]
        refine sum_congr rfl fun V _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun j _ => ?_
        ring
    _ ≤ ∑ V ∈ X.powerset, bernW X ub V * Kb * Real.exp (a * Sv V) * (Cq * (R + Sv V)) := by
        refine sum_le_sum fun V hV => mul_le_mul_of_nonneg_left (hq V (mem_powerset.1 hV)) ?_
        exact mul_nonneg (mul_nonneg (ma_b9_bernW_nonneg hub (mem_powerset.1 hV)) hKb)
          (Real.exp_pos _).le
    _ = Kb * Cq * ∑ U ∈ X.powerset, bernW X ub U * (Real.exp (a * Sv U) * (R + Sv U)) := by
        rw [mul_sum]
        refine sum_congr rfl fun V _ => ?_
        ring

private def ma_b9_hmax (X : Finset ι) (c : Finset ι → ℝ) (A ρ : ℝ) (u : ι → ℝ) : ι → ℝ × ℝ :=
  Classical.epsilon (fun h => IsSMax X c A ρ u h)

private theorem ma_b9_hmax_spec (X : Finset ι) (c : Finset ι → ℝ) (A ρ : ℝ) (u : ι → ℝ)
    (hex : ∃ h, IsSMax X c A ρ u h) : IsSMax X c A ρ u (ma_b9_hmax X c A ρ u) :=
  Classical.epsilon_spec hex

private theorem ma_b9_of_nodes (H_s_max : SMaxStmt) (H_s_compare : SCompareStmt)
    (H_s_deriv : SDerivStmt) (H_q_sq : QSqStmt) (H_b10 : B10Stmt) : MAB9Stmt := by
  intro C₀ hC₀
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = 2 * C₀ + 1 := ⟨_, rfl⟩
  have hA : 2 * C₀ + 1 ≤ A := hAdef ▸ le_rfl
  obtain ⟨cS, CS, hcS, hCS, hcomp⟩ := H_s_compare C₀ A hC₀ hA
  obtain ⟨Cq, hCq, hq⟩ := H_q_sq C₀ A hC₀ hA
  obtain ⟨Cb, hCb, hb⟩ := H_b10 C₀ A hC₀ hA
  obtain ⟨Kb, hKbdef⟩ : ∃ Kb : ℝ, Kb = Real.exp (Cb * Cq) * Cb * (1 + Cb) := ⟨_, rfl⟩
  have hKb : 0 ≤ Kb := by
    rw [hKbdef]; exact mul_nonneg (mul_nonneg (Real.exp_pos _).le hCb) (by linarith)
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = Kb * Cq := ⟨_, rfl⟩
  have hK : 0 ≤ K := by rw [hKdef]; exact mul_nonneg hKb hCq
  refine ⟨Real.exp (-K) * cS, CS + K, mul_pos (Real.exp_pos _) hcS, add_nonneg hCS hK, ?_⟩
  intro ι _ _ X cf hB ub hub
  have hex : ∀ u ∈ cube X, ∀ ρ : ℝ, (ρ = 1 ∨ ρ = -1) →
      IsSMax X cf A ρ u (ma_b9_hmax X cf A ρ u) :=
    fun u hu ρ hρ => ma_b9_hmax_spec X cf A ρ u (H_s_max C₀ A hC₀ hA X cf hB u hu ρ hρ).exists
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = ∑ j ∈ X, maR X cf j ^ 2 := ⟨_, rfl⟩
  have hR : 0 ≤ R := by rw [hRdef]; exact sum_nonneg fun j _ => sq_nonneg _
  have hΦ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt
      (fun x => ∑ U ∈ X.powerset, bernW X ub U *
        Real.exp (Real.exp (-K * x) * sFun X cf A (ub + x • (indL U - ub))))
      (∑ U ∈ X.powerset, bernW X ub U *
        (Real.exp (Real.exp (-K * t) * sFun X cf A (ub + t • (indL U - ub))) *
          (Real.exp (-K * t) * (-K * 1) * sFun X cf A (ub + t • (indL U - ub)) +
            Real.exp (-K * t) * ∑ j ∈ X, (indL U j - ub j) *
              dS X cf j (ub + t • (indL U - ub))
                (ma_b9_hmax X cf A 1 (ub + t • (indL U - ub)))
                (ma_b9_hmax X cf A (-1) (ub + t • (indL U - ub))))))
      (Set.Icc 0 1) t := by
    intro t ht
    refine ma_b9_hasDeriv_sum X.powerset (bernW X ub) K t
      (fun U x => sFun X cf A (ub + x • (indL U - ub))) _ fun U _ => ?_
    have hu : ub + t • (indL U - ub) ∈ cube X :=
      N.s_deriv_seg_mem hub (ma_b9_indL_mem X U) ht
    exact H_s_deriv C₀ A hC₀ hA X cf hB ub hub (indL U) (ma_b9_indL_mem X U) t ht.1 ht.2 _ _
      (hex _ hu 1 (Or.inl rfl)) (hex _ hu (-1) (Or.inr rfl))
  have hΨ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt
      (fun x => (∑ U ∈ X.powerset, bernW X ub U *
        Real.exp (Real.exp (-K * x) * sFun X cf A (ub + x • (indL U - ub)))) *
          Real.exp (-(K * R) * x))
      ((∑ U ∈ X.powerset, bernW X ub U *
        (Real.exp (Real.exp (-K * t) * sFun X cf A (ub + t • (indL U - ub))) *
          (Real.exp (-K * t) * (-K * 1) * sFun X cf A (ub + t • (indL U - ub)) +
            Real.exp (-K * t) * ∑ j ∈ X, (indL U j - ub j) *
              dS X cf j (ub + t • (indL U - ub))
                (ma_b9_hmax X cf A 1 (ub + t • (indL U - ub)))
                (ma_b9_hmax X cf A (-1) (ub + t • (indL U - ub)))))) *
          Real.exp (-(K * R) * t) +
        (∑ U ∈ X.powerset, bernW X ub U *
          Real.exp (Real.exp (-K * t) * sFun X cf A (ub + t • (indL U - ub)))) *
          (Real.exp (-(K * R) * t) * (-(K * R) * 1)))
      (Set.Icc 0 1) t := by
    intro t ht
    have hE : HasDerivWithinAt (fun x => Real.exp (-(K * R) * x))
        (Real.exp (-(K * R) * t) * (-(K * R) * 1)) (Set.Icc 0 1) t :=
      ((hasDerivAt_id' t).const_mul (-(K * R))).exp.hasDerivWithinAt
    exact (hΦ t ht).fun_mul hE
  have hneg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (∑ U ∈ X.powerset, bernW X ub U *
        (Real.exp (Real.exp (-K * t) * sFun X cf A (ub + t • (indL U - ub))) *
          (Real.exp (-K * t) * (-K * 1) * sFun X cf A (ub + t • (indL U - ub)) +
            Real.exp (-K * t) * ∑ j ∈ X, (indL U j - ub j) *
              dS X cf j (ub + t • (indL U - ub))
                (ma_b9_hmax X cf A 1 (ub + t • (indL U - ub)))
                (ma_b9_hmax X cf A (-1) (ub + t • (indL U - ub)))))) *
          Real.exp (-(K * R) * t) +
        (∑ U ∈ X.powerset, bernW X ub U *
          Real.exp (Real.exp (-K * t) * sFun X cf A (ub + t • (indL U - ub)))) *
          (Real.exp (-(K * R) * t) * (-(K * R) * 1)) ≤ 0 := by
    intro t ht
    obtain ⟨a, hadef⟩ : ∃ a : ℝ, a = Real.exp (-K * t) := ⟨_, rfl⟩
    have ha0 : 0 ≤ a := hadef ▸ (Real.exp_pos _).le
    have ha1 : a ≤ 1 := by
      rw [hadef, ← Real.exp_zero]
      exact Real.exp_le_exp.2 (by nlinarith [ht.1])
    rw [← hadef]
    set Sv : Finset ι → ℝ := fun U => sFun X cf A (ub + t • (indL U - ub)) with hSv
    set Dv : ι → Finset ι → ℝ := fun j U => dS X cf j (ub + t • (indL U - ub))
      (ma_b9_hmax X cf A 1 (ub + t • (indL U - ub)))
      (ma_b9_hmax X cf A (-1) (ub + t • (indL U - ub))) with hDv
    set Qv : ι → Finset ι → ℝ := fun j U => qRedraw X cf j (ub + t • (indL U - ub))
      (ma_b9_hmax X cf A 1 (ub + t • (indL U - ub)))
      (ma_b9_hmax X cf A (-1) (ub + t • (indL U - ub))) with hQv
    have hbk : ∀ j ∈ X, ∀ V ⊆ X.erase j, Real.exp (a * Sv (insert j V)) * Dv j (insert j V) -
        Real.exp (a * Sv V) * Dv j V ≤ Kb * Qv j V ^ 2 * Real.exp (a * Sv V) := by
      intro j hjX V hV
      have hjV : j ∉ V := fun h => Finset.notMem_erase j X (hV h)
      have hu : ub + t • (indL V - ub) ∈ cube X :=
        N.s_deriv_seg_mem hub (ma_b9_indL_mem X V) ht
      have hu' : ub + t • (indL (insert j V) - ub) ∈ cube X :=
        N.s_deriv_seg_mem hub (ma_b9_indL_mem X (insert j V)) ht
      have hupd := ma_b9_path_update ub hjV t
      obtain ⟨uj0, uj1⟩ := hub j hjX
      have hs0 : 0 ≤ ub j + t * (1 - ub j) := by nlinarith [ht.1]
      have hs1 : ub j + t * (1 - ub j) ≤ 1 := by nlinarith [ht.2]
      have hu'' : Function.update (ub + t • (indL V - ub)) j (ub j + t * (1 - ub j)) ∈ cube X :=
        hupd ▸ hu'
      obtain ⟨b1, b2⟩ := hb X cf hB _ hu j hjX _ _ (hex _ hu 1 (Or.inl rfl))
        (hex _ hu (-1) (Or.inr rfl)) _ hs0 hs1 _ _ (hex _ hu'' 1 (Or.inl rfl))
        (hex _ hu'' (-1) (Or.inr rfl))
      rw [hupd] at b1 b2
      have hQ := (hq X cf hB _ hu _ _ (hex _ hu 1 (Or.inl rfl))
        (hex _ hu (-1) (Or.inr rfl))).1 j hjX
      have := ma_b9_diff_le ha0 ha1 hCb hQ b1 b2
      rw [hKbdef]
      exact this
    have hqk : ∀ V ⊆ X, ∑ j ∈ X, Qv j V ^ 2 ≤ Cq * (R + Sv V) := by
      intro V _
      have hu : ub + t • (indL V - ub) ∈ cube X :=
        N.s_deriv_seg_mem hub (ma_b9_indL_mem X V) ht
      rw [hRdef]
      exact (hq X cf hB _ hu _ _ (hex _ hu 1 (Or.inl rfl)) (hex _ hu (-1) (Or.inr rfl))).2
    have hkey := ma_b9_key X hub a R Kb Cq Sv Dv Qv hKb hbk hqk
    set Φ := ∑ U ∈ X.powerset, bernW X ub U * Real.exp (a * Sv U) with hΦdef
    set X1 := ∑ U ∈ X.powerset, bernW X ub U *
      (Real.exp (a * Sv U) * ∑ j ∈ X, (indL U j - ub j) * Dv j U) with hX1
    set X2 := ∑ U ∈ X.powerset, bernW X ub U * (Real.exp (a * Sv U) * Sv U) with hX2
    have hΦ0 : 0 ≤ Φ := sum_nonneg fun U hU =>
      mul_nonneg (ma_b9_bernW_nonneg hub (mem_powerset.1 hU)) (Real.exp_pos _).le
    have e1 : ∑ U ∈ X.powerset, bernW X ub U * (Real.exp (a * Sv U) *
        (a * (-K * 1) * Sv U + a * ∑ j ∈ X, (indL U j - ub j) * Dv j U)) =
        a * X1 - K * a * X2 := by
      rw [hX1, hX2, mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun U _ => ?_
      ring
    have e2 : ∑ U ∈ X.powerset, bernW X ub U * (Real.exp (a * Sv U) * (R + Sv U)) =
        R * Φ + X2 := by
      rw [hΦdef, hX2, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun U _ => ?_
      ring
    rw [e2, ← hKdef] at hkey
    rw [e1]
    have hEt : 0 ≤ Real.exp (-(K * R) * t) := (Real.exp_pos _).le
    have h1 : a * (X1 - K * (R * Φ + X2)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos ha0 (by linarith)
    have h2 : (a - 1) * (K * R * Φ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (mul_nonneg (mul_nonneg hK hR) hΦ0)
    have e3 : (a * X1 - K * a * X2) * Real.exp (-(K * R) * t) +
        Φ * (Real.exp (-(K * R) * t) * (-(K * R) * 1)) =
        Real.exp (-(K * R) * t) * (a * (X1 - K * (R * Φ + X2)) + (a - 1) * (K * R * Φ)) := by
      ring
    rw [e3]
    exact mul_nonpos_of_nonneg_of_nonpos hEt (by linarith)
  have hmono := ma_b9_antitone hΨ hneg
  simp only [mul_zero, Real.exp_zero, one_mul, mul_one, zero_smul, add_zero] at hmono
  rw [← sum_mul, ma_b9_sum_bernW, one_mul] at hmono
  have hp1 : ∀ U : Finset ι, ub + (1 : ℝ) • (indL U - ub) = indL U := fun U => by simp
  simp only [hp1] at hmono
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = ∑ U ∈ X.powerset, bernW X ub U *
      Real.exp (Real.exp (-K) * sFun X cf A (indL U)) := ⟨_, rfl⟩
  rw [← hTdef] at hmono
  have hT : T ≤ Real.exp (sFun X cf A ub + K * R) := by
    have hEE : Real.exp (-(K * R)) * Real.exp (K * R) = 1 := by
      rw [← Real.exp_add]; simp
    calc T = T * Real.exp (-(K * R)) * Real.exp (K * R) := by rw [mul_assoc, hEE, mul_one]
      _ ≤ Real.exp (sFun X cf A ub) * Real.exp (K * R) :=
          mul_le_mul_of_nonneg_right hmono (Real.exp_pos _).le
      _ = Real.exp (sFun X cf A ub + K * R) := by rw [Real.exp_add]
  have hlow : bernExp X ub (fun U => Real.exp (Real.exp (-K) * cS * maZsq X cf (indL U))) ≤ T := by
    rw [hTdef]
    unfold bernExp
    refine sum_le_sum fun U hU => mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
      (ma_b9_bernW_nonneg hub (mem_powerset.1 hU))
    have := (hcomp X cf hB (indL U) (ma_b9_indL_mem X U)).1
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
  have hup := (hcomp X cf hB ub hub).2.1
  have hZ : 0 ≤ maZsq X cf ub := sum_nonneg fun i _ => sq_nonneg _
  refine hlow.trans (hT.trans (Real.exp_le_exp.2 ?_))
  rw [← hRdef]
  nlinarith [mul_nonneg hCS hR, mul_nonneg hK hZ]

end ma_b9_aux

/-- Frozen node `ma_b9` (`SCScoresNodes.lean:70`). -/
theorem ma_b9 : MAB9Stmt :=
  ma_b9_of_nodes _root_.CritFPTAS.SCScores.F.s_max _root_.CritFPTAS.SCScores.F.s_compare
    _root_.CritFPTAS.SCScores.F.s_deriv _root_.CritFPTAS.SCScores.F.q_sq
    _root_.CritFPTAS.SCScores.F.b10

/-- Frozen node `lab_repr` (`SCScoresSubNodes.lean:28`). -/
theorem lab_repr {d : ℕ} (hd : 2 ≤ d) : LabReprStmt d :=
  N.lab_repr hd

/-- Frozen node `lab_pos` (`SCScoresNodes.lean:77`). -/
theorem lab_pos {d : ℕ} (hd : 2 ≤ d) : LabPosStmt d :=
  N.lab_pos hd

/-- Frozen node `lab_score` (`SCScoresNodes.lean:83`). -/
theorem lab_score {d : ℕ} (hd : 2 ≤ d) : LabScoreStmt d :=
  N.lab_score hd (_root_.CritFPTAS.SCScores.F.lab_repr hd)

/-- Frozen node `lab_hess_eq` (`SCScoresNodes.lean:89`). -/
theorem lab_hess_eq {d : ℕ} (hd : 2 ≤ d) : LabHessEqStmt d :=
  N.lab_hess_eq hd (_root_.CritFPTAS.SCScores.F.lab_repr hd)

/-- Frozen node `lab_hess_row` (`SCScoresNodes.lean:95`). -/
theorem lab_hess_row {d : ℕ} (hd : 2 ≤ d) (hsum : SCClkRows.CovSumStmt d) : LabHessRowStmt d :=
  N.lab_hess_row hd hsum (_root_.CritFPTAS.SCScores.F.lab_score hd)
    (_root_.CritFPTAS.SCScores.F.lab_hess_eq hd)

/-- Frozen node `lab_rj` (`SCScoresNodes.lean:101`). -/
theorem lab_rj {d : ℕ} (hd : 2 ≤ d) : LabRjStmt d :=
  N.lab_rj hd (_root_.CritFPTAS.SCScores.F.lab_hess_eq hd)

/-! ### SC-SCORES targets (exports: `scores_b9`, `lab_score`) -/

/-- Frozen target `scores_b9` (`SCScores.lean:70`). -/
theorem scores_b9 {d : ℕ} (hd : 2 ≤ d) (hrows : SCClkRows.CovRowsStmt d)
    (hsum : SCClkRows.CovSumStmt d) : ScoresStmt d :=
  Asm.scores_b9_of_nodes hrows F.ma_b9 (F.lab_pos hd) (F.lab_score hd) (F.lab_hess_row hd hsum)
    (F.lab_rj hd)

/-- Target `scores_b9` with CLOCKS-ROWS interfaces discharged (`SCCLKHARD-design.md` §11.5). -/
theorem scores_b9_root {d : ℕ} (hd : 2 ≤ d) : ScoresStmt d :=
  F.scores_b9 hd (SCClkRows.covrows hd) (SCClkRows.covsum hd)

end F
end SCScores

namespace SCClkHard
namespace F

open Finset SCScores

/-- Frozen node `c36` (`SCClkHardNodes.lean:39`). -/
theorem c36 {d : ℕ} (hd : 2 ≤ d) : C36Stmt d :=
  N.c36 hd (_root_.CritFPTAS.SCScores.F.lab_repr hd)

/-- Frozen node `unbiased` (`SCClkHardNodes.lean:47`). -/
theorem unbiased {d : ℕ} (hd : 2 ≤ d) : UnbiasedStmt d :=
  N.unbiased hd

/-- Frozen node `mean_pi` (`SCClkHardNodes.lean:53`). -/
theorem mean_pi {d : ℕ} (hd : 2 ≤ d) : MeanPiStmt d :=
  N.mean_pi hd (_root_.CritFPTAS.SCClkHard.F.unbiased hd) (_root_.CritFPTAS.SCClkHard.F.c36 hd)

/-- Frozen node `fhat_bound` (`SCClkHardNodes.lean:57`). -/
theorem fhat_bound {d : ℕ} (hd : 2 ≤ d) : FHatBoundStmt d :=
  N.fhat_bound hd

/-- Frozen node `tensor` (`SCClkHardNodes.lean:65`). -/
theorem tensor : TensorStmt :=
  N.tensor

/-- Frozen node `holder_renyi` (`SCClkHardNodes.lean:70`). -/
theorem holder_renyi : HolderRenyiStmt :=
  N.holder_renyi

/-- Frozen node `c39_fixed_of_nodes` (`SCClkHardNodes.lean:79`). -/
theorem c39_fixed_of_nodes {d : ℕ} (hd : 2 ≤ d) (h36 : C36Stmt d) (hub : UnbiasedStmt d)
    (hmean : MeanPiStmt d) (hfb : FHatBoundStmt d) (hten : TensorStmt)
    (hhol : HolderRenyiStmt) : C39FixedStmt d :=
  N.c39_fixed_of_nodes hd h36 hub hmean hfb hten hhol

/-- Frozen node `rate_lb` (`SCClkHardNodes.lean:90`). -/
theorem rate_lb {d : ℕ} (hd : 2 ≤ d) : RateLBStmt d :=
  N.rate_lb hd

/-- Frozen node `rate_cmp` (`SCClkHardNodes.lean:95`). -/
theorem rate_cmp {d : ℕ} (hd : 2 ≤ d) : RateCmpStmt d :=
  N.rate_cmp hd

/-- Frozen node `c38_bar` (`SCClkHardNodes.lean:101`). -/
theorem c38_bar {d : ℕ} (hd : 2 ≤ d) : C38BarStmt d :=
  N.c38_bar hd

/-- Frozen node `c38_row` (`SCClkHardNodes.lean:109`). -/
theorem c38_row {d : ℕ} (hd : 2 ≤ d) (hsum : SCClkRows.CovSumStmt d) : C38RowStmt d :=
  N.c38_row hd hsum (_root_.CritFPTAS.SCClkHard.F.rate_lb hd)

/-- Frozen node `c38_col` (`SCClkHardNodes.lean:118`). -/
theorem c38_col {d : ℕ} (hd : 2 ≤ d) (hsum : SCClkRows.CovSumStmt d)
    (hdesc : SCClkRows.DescMassStmt d) : C38ColStmt d :=
  N.c38_col hd hsum hdesc (_root_.CritFPTAS.SCClkHard.F.rate_lb hd)

/-- Frozen node `c38_hs_diag` (`SCClkHardSubNodes.lean:48`). -/
theorem c38_hs_diag {d : ℕ} (hd : 2 ≤ d) : C38HSDiagStmt d :=
  N.c38_hs_diag hd (_root_.CritFPTAS.SCClkHard.F.rate_lb hd)

/-- Frozen node `c38_hs_off` (`SCClkHardSubNodes.lean:62`). -/
theorem c38_hs_off {d : ℕ} (hd : 2 ≤ d) : C38HSOffStmt d :=
  N.c38_hs_off hd (_root_.CritFPTAS.SCClkHard.F.rate_lb hd)

/-- Frozen node `c38_hs` (`SCClkHardNodes.lean:128`). -/
theorem c38_hs {d : ℕ} (hd : 2 ≤ d) : C38HSStmt d :=
  c38_hs_of_parts hd (F.c38_hs_diag hd) (F.c38_hs_off hd)

/-- Frozen node `c37_gen` (`SCClkHardNodes.lean:141`). -/
theorem c37_gen {d : ℕ} (hd : 2 ≤ d) (hsum : SCClkRows.CovSumStmt d)
    (hdesc : SCClkRows.DescMassStmt d) : C37GenStmt d :=
  N.c37_gen hd hsum hdesc (_root_.CritFPTAS.SCClkHard.F.rate_lb hd)
    (_root_.CritFPTAS.SCClkHard.F.rate_cmp hd) (_root_.CritFPTAS.SCClkHard.F.c38_bar hd)
    (_root_.CritFPTAS.SCClkHard.F.c38_row hd hsum)
    (_root_.CritFPTAS.SCClkHard.F.c38_col hd hsum hdesc)
    (_root_.CritFPTAS.SCClkHard.F.c38_hs hd)

/-- Frozen node `c37_quiet` (`SCClkHardSubNodes.lean:30`). -/
theorem c37_quiet {d : ℕ} (hd : 2 ≤ d) : C37QuietStmt d :=
  N.c37_quiet hd

/-- Frozen node `c37_ann` (`SCClkHardSubNodes.lean:36`). -/
theorem c37_ann {d : ℕ} (hd : 2 ≤ d) : C37AnnStmt d :=
  N.c37_ann hd (_root_.CritFPTAS.SCClkHard.F.rate_lb hd)

/-- Frozen node `c37_multi` (`SCClkHardSubNodes.lean:42`). -/
theorem c37_multi {d : ℕ} (hd : 2 ≤ d) : C37MultiStmt d :=
  N.c37_multi hd

/-- Frozen node `c37_expand` (`SCClkHardNodes.lean:149`). -/
theorem c37_expand {d : ℕ} (hd : 2 ≤ d) : C37ExpandStmt d :=
  c37_expand_of_cases (F.c37_quiet hd) (F.c37_ann hd) (F.c37_multi hd)

/-- Frozen node `c37_iter` (`SCClkHardNodes.lean:155`). -/
theorem c37_iter : C37IterStmt :=
  N.c37_iter

/-! ### CLOCKS-HARD targets (exports: `hard_c39`, `nonsep_count`) -/

/-- Frozen target `hard_c39` (`SCClkHard.lean:300`). -/
theorem hard_c39 {d : ℕ} (hd : 2 ≤ d) (hrows : SCClkRows.CovRowsStmt d)
    (hsum : SCClkRows.CovSumStmt d) (hdesc : SCClkRows.DescMassStmt d) : HardStmt d :=
  Asm.hard_of_disc_fixed hd hrows
    (Asm.c37_disc_of_nodes hd F.c37_iter (F.c37_expand hd) (F.c37_gen hd hsum hdesc))
    (F.c39_fixed_of_nodes hd (F.c36 hd) (F.unbiased hd) (F.mean_pi hd) (F.fhat_bound hd) F.tensor
      F.holder_renyi)

/-- Export `nonsep_count` (`SCClkHardN_nonsep_count.lean:115`). -/
theorem nonsep_count {d : ℕ} (hd : 2 ≤ d) (hc4 : SCClkRows.RootCostStmt d) : NonSepStmt d :=
  N.nonsep_count hd hc4

/-- Target `hard_c39` with CLOCKS-ROWS interfaces discharged (`SCCLKHARD-design.md` §11.5). -/
theorem hard_c39_root {d : ℕ} (hd : 2 ≤ d) : HardStmt d :=
  F.hard_c39 hd (SCClkRows.covrows hd) (SCClkRows.covsum hd) (SCClkRows.N.descMass_ball_stmt hd)

/-- Export `nonsep_count` with (C4) discharged (`SCCLKHARD-design.md` §11.5). -/
theorem nonsep_count_root {d : ℕ} (hd : 2 ≤ d) : NonSepStmt d :=
  F.nonsep_count hd (SCClkRows.rootcost hd)

end F
end SCClkHard
end CritFPTAS
