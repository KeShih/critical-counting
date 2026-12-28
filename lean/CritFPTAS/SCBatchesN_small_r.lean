import CritFPTAS.SCBatchesStmts
import CritFPTAS.SCTransportFinal

/-!
# SC-BATCHES node [SMALL-R] `small_r`: proof (the frozen type `SmallRStmt`)

Source: `proof/batches.md:5`. No `may_assume` inputs. Sorry-free.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace CritFPTAS.SCBatches.N

open CritFPTAS.SCBatches

private lemma cutCharge_nonneg {d : ℕ} (hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1) (x : V) :
    0 ≤ SCCutsPre.cutCharge G d x := by
  unfold SCCutsPre.cutCharge
  have h1 : 0 ≤ ∑' j : ℕ, ((1 + (j : ℝ)) ^ 6)⁻¹ * Walks.failProb G d j x :=
    tsum_nonneg fun j => mul_nonneg (by positivity)
      (Walks.failProb_nonneg (G := G) (by omega) hdeg j x)
  have h2 : 0 ≤ cycleSum G d x := SCPos0.cycleSum_nonneg G d x
  have h3 : 0 ≤ SCGen.degDefect G d x := by
    unfold SCGen.degDefect
    have hdx : (G.degree x : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hdeg x
    have : (G.degree x : ℝ) / ((d : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 hdx
    linarith
  linarith

private lemma Vc_pos_and_le_one {d : ℕ} (hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1)
    {W : V → ℝ} (hW : ∀ z, 0 ≤ W z) (x : V) :
    0 < SCCutsPre.Vc G d W x ∧ SCCutsPre.Vc G d W x ≤ 1 := by
  refine ⟨?_, by unfold SCCutsPre.Vc SCTransport.Vfun; exact min_le_left _ _⟩
  set g : V → ℝ := fun y =>
    SCPos0.posE G d y + (Fintype.card V : ℝ)⁻¹ + SCCutsPre.cutCharge G d y
  have hg : ∀ y, 0 ≤ g y := fun y =>
    add_nonneg (add_nonneg (SCPos0.posE_nonneg G d y) (by positivity))
      (cutCharge_nonneg hd G hdeg y)
  have hcard : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨x⟩
  have hgx : 0 < g x := by
    have h1 := SCPos0.posE_nonneg G d x
    have h2 : (0 : ℝ) < (Fintype.card V : ℝ)⁻¹ := inv_pos.2 hcard
    have h3 := cutCharge_nonneg hd G hdeg x
    linarith
  have hSop_g : 0 < SCTransport.Sop G d g x :=
    lt_of_lt_of_le hgx (SCTransport.v0b_le_Sop G d g hg x)
  have hV0 : 0 < SCTransport.V0 G d (SCCutsPre.cutCharge G d) x :=
    lt_min one_pos hSop_g
  have hSop_W : 0 ≤ SCTransport.Sop G d W x := SCTransport.v0b_Sop_nonneg G d W hW x
  unfold SCCutsPre.Vc SCTransport.Vfun
  exact lt_min one_pos (by linarith)

private lemma abs_Yrow_le_one {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v)
    {a₀ x : V} (hadj : G.Adj a₀ x) (σ : V → Bool) :
    |SCCutsPre.Yrow (SCProb.hcMu G lam) a₀ x σ| ≤ 1 := by
  set μ := SCProb.hcMu G lam
  have hμ0 : ∀ τ, 0 ≤ μ τ := SCPositive.hcMu_nonneg G hlam
  have hμ1 : ∑ τ, μ τ = 1 := SCPositive.hcMu_sum_one G hlam
  have hocc : ∀ (z : V) (τ : V → Bool), 0 ≤ SCCutsPre.occB z τ ∧ SCCutsPre.occB z τ ≤ 1 :=
    fun z τ => by
      unfold SCCutsPre.occB; split_ifs <;> norm_num
  have hsub : 1 - SCCutsPre.Ex μ (SCCutsPre.occB a₀) =
      ∑ τ, μ τ * (1 - SCCutsPre.occB a₀ τ) := by
    calc 1 - SCCutsPre.Ex μ (SCCutsPre.occB a₀)
        = (∑ τ, μ τ) - ∑ τ, μ τ * SCCutsPre.occB a₀ τ := by rw [hμ1]; rfl
      _ = ∑ τ, (μ τ - μ τ * SCCutsPre.occB a₀ τ) := by rw [← Finset.sum_sub_distrib]
      _ = ∑ τ, μ τ * (1 - SCCutsPre.occB a₀ τ) := Finset.sum_congr rfl fun τ _ => by ring
  have hnum_nn : 0 ≤ SCCutsPre.Ex μ (SCCutsPre.occB x) :=
    Finset.sum_nonneg fun τ _ => mul_nonneg (hμ0 τ) (hocc x τ).1
  have hnum_le : SCCutsPre.Ex μ (SCCutsPre.occB x) ≤ 1 - SCCutsPre.Ex μ (SCCutsPre.occB a₀) := by
    rw [hsub]
    refine Finset.sum_le_sum fun τ _ => ?_
    by_cases hx : τ x = true
    · by_cases ha : τ a₀ = true
      · have hnot : ¬ IsIndep G (SCProb.occSet τ) := fun hind =>
          hind a₀ (by simp [SCProb.occSet, ha]) x (by simp [SCProb.occSet, hx]) hadj
        have hμz : μ τ = 0 := by
          change SCProb.hcWeight G lam τ / ∑ τ', SCProb.hcWeight G lam τ' = 0
          simp [SCProb.hcWeight, hnot]
        simp [hμz]
      · have haf : τ a₀ = false := Bool.eq_false_iff.2 ha
        simp [SCCutsPre.occB, hx, haf]
    · have hxf : τ x = false := Bool.eq_false_iff.2 hx
      have h0 : SCCutsPre.occB x τ = 0 := by simp [SCCutsPre.occB, hxf]
      rw [h0, mul_zero]
      exact mul_nonneg (hμ0 τ) (by linarith [(hocc a₀ τ).2])
  have hden_nn : 0 ≤ 1 - SCCutsPre.Ex μ (SCCutsPre.occB a₀) := hnum_nn.trans hnum_le
  have hs0 : 0 ≤ SCCutsPre.sRow μ a₀ x := div_nonneg hnum_nn hden_nn
  have hs1 : SCCutsPre.sRow μ a₀ x ≤ 1 := div_le_one_of_le₀ hnum_le hden_nn
  have hprod0 : 0 ≤ SCCutsPre.sRow μ a₀ x * (1 - SCCutsPre.occB a₀ σ) :=
    mul_nonneg hs0 (by linarith [(hocc a₀ σ).2])
  have hprod1 : SCCutsPre.sRow μ a₀ x * (1 - SCCutsPre.occB a₀ σ) ≤ 1 :=
    mul_le_one₀ hs1 (by linarith [(hocc a₀ σ).2]) (by linarith [(hocc a₀ σ).1])
  unfold SCCutsPre.Yrow
  exact abs_le.2 ⟨by linarith [(hocc x σ).2], by linarith [(hocc x σ).1]⟩

/-- **[SMALL-R]** (`proof/batches.md:5`). -/
theorem small_r_proof {d : ℕ} (hd : 2 ≤ d) : SmallRStmt d := by
  intro c0 R0 hc0
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  set C : ℝ := (d : ℝ) ^ ((R0 : ℝ) / c0) with hCdef
  have hCpos : 0 < C := Real.rpow_pos_of_pos hd0 _
  refine ⟨C, hCpos.le, fun V _ _ G _ hdeg lam hlam W hW a₀ x hadj hR σ _ => ?_⟩
  obtain ⟨hv_pos, hv_le⟩ := Vc_pos_and_le_one hd G hdeg hW x
  have hsc := (SCTransport.scale_bounds hd hc0 hv_pos hv_le).1
  have hR' : (2 : ℝ) ^ SCTransport.scIdx d c0 (SCCutsPre.Vc G d W x) ≤ (R0 : ℝ) := by
    have : (2 ^ SCTransport.scIdx d c0 (SCCutsPre.Vc G d W x) : ℕ) ≤ R0 := hR.le
    exact_mod_cast this
  have hexp : -(2 * (R0 : ℝ)) / c0 ≤
      -(2 * (2 : ℝ) ^ SCTransport.scIdx d c0 (SCCutsPre.Vc G d W x)) / c0 :=
    div_le_div_of_nonneg_right (by linarith) hc0.le
  have hpow : (C⁻¹) ^ 2 ≤ SCCutsPre.Vc G d W x := by
    have hsq : (C⁻¹) ^ 2 = (d : ℝ) ^ (-(2 * (R0 : ℝ)) / c0) := by
      rw [hCdef, sq, ← Real.rpow_neg hd0.le, ← Real.rpow_add hd0]
      congr 1; ring
    rw [hsq]
    exact (Real.rpow_le_rpow_of_exponent_le hd1 hexp).trans hsc.le
  have hsqrt : C⁻¹ ≤ Real.sqrt (SCCutsPre.Vc G d W x) := Real.le_sqrt_of_sq_le hpow
  have h1 : (1 : ℝ) ≤ C * Real.sqrt (SCCutsPre.Vc G d W x) := by
    calc (1 : ℝ) = C * C⁻¹ := (mul_inv_cancel₀ hCpos.ne').symm
      _ ≤ C * Real.sqrt (SCCutsPre.Vc G d W x) := mul_le_mul_of_nonneg_left hsqrt hCpos.le
  exact (abs_Yrow_le_one G hlam hadj σ).trans h1

end CritFPTAS.SCBatches.N
