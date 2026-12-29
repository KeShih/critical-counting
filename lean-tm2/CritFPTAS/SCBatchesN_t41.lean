import CritFPTAS.SCBatchesStmts
import CritFPTAS.SCAngSSM
import CritFPTAS.SCTransportFinal
import CritFPTAS.CycleSumBound
import CritFPTAS.WalksCycleA
import Mathlib.Analysis.MeanInequalities

/-!
# SC-BATCHES node [T41] `t41`: proof of `T41Stmt` (`proof/batches.md:110-116`)

Inputs: `SCCutsPre.P4Stmt d`, `J2Stmt d`, `J4Stmt d`, `J8Stmt d`. Sorry-free.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace CritFPTAS.SCBatches.N

open CritFPTAS.SCBatches

namespace T41Aux

/-! ## Section 1: Elementary analytic, `V`/`Rsc`, and `cycleSum` lemmas -/

lemma sop_nonneg {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) {g : V → ℝ} (hg : ∀ y, 0 ≤ g y) (x : V) : 0 ≤ SCTransport.Sop G d g x := by
  unfold SCTransport.Sop
  exact Finset.sum_nonneg fun l _ => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun y _ => mul_nonneg (SCPos0.greenLen_nonneg G d l x y) (hg y))

lemma cutCharge_nonneg {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (x : V) :
    0 ≤ SCCutsPre.cutCharge G d x := by
  unfold SCCutsPre.cutCharge
  have h1 : 0 ≤ ∑' j : ℕ, ((1 + (j : ℝ)) ^ 6)⁻¹ * Walks.failProb G d j x :=
    tsum_nonneg fun j => mul_nonneg (by positivity)
      (Walks.failProb_nonneg (G := G) (by omega) hdeg j x)
  have h2 := SCPos0.cycleSum_nonneg G d x
  have h3 : 0 ≤ SCGen.degDefect G d x := by
    unfold SCGen.degDefect
    have hdx : (G.degree x : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hdeg x
    have : (G.degree x : ℝ) / ((d : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 hdx
    linarith
  linarith

lemma one_le_greenLen_zero {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (x : V) : 1 ≤ Walks.greenLen G d 0 x x := by
  unfold Walks.greenLen
  have hmem : SimpleGraph.Path.nil ∈
      (univ : Finset (G.Path x x)).filter (fun p => p.1.length = 0) := by simp
  have h := Finset.single_le_sum
    (f := fun p : G.Path x x => ((d : ℝ)⁻¹) ^ p.1.length)
    (fun _ _ => pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _) hmem
  simpa using h

lemma g_le_sop {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) {g : V → ℝ} (hg : ∀ y, 0 ≤ g y) (x : V) : g x ≤ SCTransport.Sop G d g x := by
  have hcard : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨x⟩
  have h0mem : 0 ∈ range (Fintype.card V) := mem_range.2 hcard
  have hsum : Walks.greenLen G d 0 x x * g x ≤ ∑ y, Walks.greenLen G d 0 x y * g y :=
    Finset.single_le_sum (fun y _ => mul_nonneg (SCPos0.greenLen_nonneg G d 0 x y) (hg y))
      (mem_univ x)
  have hge : g x ≤ Walks.greenLen G d 0 x x * g x := by
    simpa using mul_le_mul_of_nonneg_right (one_le_greenLen_zero G d x) (hg x)
  have hterm : g x ≤ (((1 : ℝ) + (0 : ℕ)) ^ 4)⁻¹ * ∑ y, Walks.greenLen G d 0 x y * g y := by
    simpa using hge.trans hsum
  unfold SCTransport.Sop
  exact hterm.trans (Finset.single_le_sum
    (f := fun l => (((1 : ℝ) + (l : ℕ)) ^ 4)⁻¹ * ∑ y, Walks.greenLen G d l x y * g y)
    (fun l _ => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun y _ => mul_nonneg (SCPos0.greenLen_nonneg G d l x y) (hg y))) h0mem)

lemma V0c_pos {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (x : V) :
    0 < SCCutsPre.V0c G d x := by
  unfold SCCutsPre.V0c SCTransport.V0
  refine lt_min zero_lt_one ?_
  set g : V → ℝ := fun y => SCPos0.posE G d y + (Fintype.card V : ℝ)⁻¹ + SCCutsPre.cutCharge G d y
  have hg : ∀ y, 0 ≤ g y := fun y =>
    add_nonneg (add_nonneg (SCPos0.posE_nonneg G d y) (by positivity))
      (cutCharge_nonneg G hd hdeg y)
  have hcard : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨x⟩
  have hgx : 0 < g x := by
    have h1 : 0 < (Fintype.card V : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hcard)
    have h2 := SCPos0.posE_nonneg G d x
    have h3 := cutCharge_nonneg G hd hdeg x
    dsimp [g]; linarith
  exact lt_of_lt_of_le hgx (g_le_sop G d hg x)

lemma V0c_le_Vc {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) {W : V → ℝ} (hW : ∀ z, 0 ≤ W z) (x : V) :
    SCCutsPre.V0c G d x ≤ SCCutsPre.Vc G d W x := by
  unfold SCCutsPre.Vc SCTransport.Vfun SCCutsPre.V0c
  exact le_min (min_le_left _ _) (by linarith [sop_nonneg G d hW x])

lemma Vc_pos_le_one {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {W : V → ℝ} (hW : ∀ z, 0 ≤ W z) (x : V) :
    0 < SCCutsPre.Vc G d W x ∧ SCCutsPre.Vc G d W x ≤ 1 :=
  ⟨lt_of_lt_of_le (V0c_pos G hd hdeg x) (V0c_le_Vc G d hW x), min_le_left _ _⟩

lemma cycleSum_le_Vc {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {W : V → ℝ} (hW : ∀ z, 0 ≤ W z) (x : V) :
    cycleSum G d x ≤ SCCutsPre.Vc G d W x := by
  have h34 : cycleSum G d x ≤ 3 / 4 := cycleSum_le_three_quarters d hd G hdeg x
  have hcs_le_cc : cycleSum G d x ≤ SCCutsPre.cutCharge G d x := by
    unfold SCCutsPre.cutCharge
    have h1 : 0 ≤ ∑' j : ℕ, ((1 + (j : ℝ)) ^ 6)⁻¹ * Walks.failProb G d j x :=
      tsum_nonneg fun j => mul_nonneg (by positivity)
        (Walks.failProb_nonneg (G := G) (by omega) hdeg j x)
    have h3 : 0 ≤ SCGen.degDefect G d x := by
      unfold SCGen.degDefect
      have hdx : (G.degree x : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hdeg x
      have : (G.degree x : ℝ) / ((d : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 hdx
      linarith
    linarith
  set g : V → ℝ := fun y => SCPos0.posE G d y + (Fintype.card V : ℝ)⁻¹ + SCCutsPre.cutCharge G d y
  have hg : ∀ y, 0 ≤ g y := fun y =>
    add_nonneg (add_nonneg (SCPos0.posE_nonneg G d y) (by positivity))
      (cutCharge_nonneg G hd hdeg y)
  have hcs_le_g : cycleSum G d x ≤ g x := by
    have h1 := SCPos0.posE_nonneg G d x
    have h2 : (0 : ℝ) ≤ (Fintype.card V : ℝ)⁻¹ := by positivity
    dsimp [g]; linarith
  have hV0 : cycleSum G d x ≤ SCCutsPre.V0c G d x := by
    unfold SCCutsPre.V0c SCTransport.V0
    exact le_min (by linarith) (hcs_le_g.trans (g_le_sop G d hg x))
  exact hV0.trans (V0c_le_Vc G d hW x)

lemma scale_upper_Rsc {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {c0 : ℝ} (hc0 : 0 < c0) {W : V → ℝ} (hW : ∀ z, 0 ≤ W z) (x : V)
    (hR : 2 ≤ Rsc G d c0 W x) :
    SCCutsPre.Vc G d W x ≤ (d : ℝ) ^ (-(Rsc G d c0 W x : ℝ) / c0) := by
  have hV := Vc_pos_le_one G hd hdeg hW x
  have hidx : 1 ≤ SCTransport.scIdx d c0 (SCCutsPre.Vc G d W x) := by
    by_contra h0
    have h0' : SCTransport.scIdx d c0 (SCCutsPre.Vc G d W x) = 0 := by omega
    unfold Rsc at hR; rw [h0'] at hR; omega
  have h := (SCTransport.scale_bounds hd hc0 hV.1 hV.2).2 hidx
  simpa [Rsc] using h

lemma exp_sqrt_sub_lin_le {α β R : ℝ} (hα : 0 < α) (hR : 0 ≤ R) :
    Real.exp (β * Real.sqrt R - α * R) ≤ Real.exp (β ^ 2 / (4 * α)) := by
  apply Real.exp_le_exp.2
  have hsq : 0 ≤ (Real.sqrt α * Real.sqrt R - β / (2 * Real.sqrt α)) ^ 2 := sq_nonneg _
  have h1 : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα.le
  have h2 : Real.sqrt R ^ 2 = R := Real.sq_sqrt hR
  have hα0 : Real.sqrt α ≠ 0 := (Real.sqrt_pos.2 hα).ne'
  have hexp : (Real.sqrt α * Real.sqrt R - β / (2 * Real.sqrt α)) ^ 2 =
      α * R - β * Real.sqrt R + β ^ 2 / (4 * α) := by
    have h2a : (2 : ℝ) * Real.sqrt α ≠ 0 := mul_ne_zero two_ne_zero hα0
    have hmid : 2 * (Real.sqrt α * Real.sqrt R) * (β / (2 * Real.sqrt α)) = β * Real.sqrt R := by
      calc 2 * (Real.sqrt α * Real.sqrt R) * (β / (2 * Real.sqrt α))
          = (2 * Real.sqrt α) / (2 * Real.sqrt α) * (β * Real.sqrt R) := by ring
        _ = β * Real.sqrt R := by rw [div_self h2a, one_mul]
    have hlast : (β / (2 * Real.sqrt α)) ^ 2 = β ^ 2 / (4 * α) := by
      rw [div_pow, mul_pow, h1]; ring
    rw [sub_sq, mul_pow, h1, h2, hmid, hlast]
  linarith

lemma mul_exp_neg_le {κ R : ℝ} (hκ : 0 < κ) (hR : 0 ≤ R) :
    R * Real.exp (-(κ * R)) ≤ 1 / κ := by
  have h1 : κ * R ≤ Real.exp (κ * R) := by linarith [Real.add_one_le_exp (κ * R)]
  rw [Real.exp_neg, le_div_iff₀ hκ]
  calc R * (Real.exp (κ * R))⁻¹ * κ = (κ * R) * (Real.exp (κ * R))⁻¹ := by ring
    _ ≤ Real.exp (κ * R) * (Real.exp (κ * R))⁻¹ :=
        mul_le_mul_of_nonneg_right h1 (inv_nonneg.2 (Real.exp_pos _).le)
    _ = 1 := mul_inv_cancel₀ (Real.exp_pos _).ne'

lemma pow6_mul_exp_neg_le {α R : ℝ} (hα : 0 < α) (hR : 0 ≤ R) :
    R ^ 6 * Real.exp (-(α * R)) ≤ 720 / α ^ 6 := by
  have h1 : (α * R) ^ 6 / (Nat.factorial 6 : ℝ) ≤ Real.exp (α * R) :=
    Real.pow_div_factorial_le_exp (α * R) (mul_nonneg hα.le hR) 6
  have hfac : (Nat.factorial 6 : ℝ) = 720 := by norm_num [Nat.factorial]
  rw [hfac] at h1
  have h2 : (α * R) ^ 6 ≤ 720 * Real.exp (α * R) := by linarith
  rw [Real.exp_neg, le_div_iff₀ (pow_pos hα 6)]
  have h3 : R ^ 6 * (Real.exp (α * R))⁻¹ * α ^ 6 = (α * R) ^ 6 * (Real.exp (α * R))⁻¹ := by ring
  rw [h3]
  calc (α * R) ^ 6 * (Real.exp (α * R))⁻¹
      ≤ (720 * Real.exp (α * R)) * (Real.exp (α * R))⁻¹ :=
        mul_le_mul_of_nonneg_right h2 (inv_nonneg.2 (Real.exp_pos _).le)
    _ = 720 := by rw [mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]

lemma sum_rpow_le_holder {α : Type*} (S : Finset α) {w f : α → ℝ} {ν : ℝ}
    (hν0 : 0 < ν) (hν1 : ν < 1) (hw : ∀ a ∈ S, 0 ≤ w a) (hf : ∀ a ∈ S, 0 ≤ f a)
    (hw1 : ∑ a ∈ S, w a ≤ 1) :
    ∑ a ∈ S, w a * f a ^ ν ≤ (∑ a ∈ S, w a * f a) ^ ν := by
  have h1ν : 0 < 1 - ν := by linarith
  have hpq : Real.HolderConjugate (1 / ν) (1 / (1 - ν)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨by rw [one_lt_div hν0]; exact hν1, ?_⟩
    simp
  have hhold := Real.inner_le_Lp_mul_Lq S
    (fun a => (w a * f a) ^ ν) (fun a => (w a) ^ (1 - ν)) hpq
  have hlhs : ∑ a ∈ S, w a * f a ^ ν = ∑ a ∈ S, (w a * f a) ^ ν * (w a) ^ (1 - ν) := by
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Real.mul_rpow (hw a ha) (hf a ha)]
    calc w a * f a ^ ν = (w a ^ (ν + (1 - ν))) * f a ^ ν := by simp
      _ = (w a ^ ν * w a ^ (1 - ν)) * f a ^ ν := by
          by_cases hwa : w a = 0
          · simp [hwa, Real.zero_rpow hν0.ne', Real.zero_rpow h1ν.ne']
          · rw [Real.rpow_add (lt_of_le_of_ne (hw a ha) (Ne.symm hwa))]
      _ = w a ^ ν * f a ^ ν * w a ^ (1 - ν) := by ring
  have hr1 : (∑ a ∈ S, |(w a * f a) ^ ν| ^ (1 / ν)) ^ (1 / (1 / ν)) =
      (∑ a ∈ S, w a * f a) ^ ν := by
    rw [one_div_one_div]
    congr 1
    refine Finset.sum_congr rfl fun a ha => ?_
    have hnn : 0 ≤ w a * f a := mul_nonneg (hw a ha) (hf a ha)
    rw [abs_of_nonneg (Real.rpow_nonneg hnn _), ← Real.rpow_mul hnn, mul_one_div_cancel hν0.ne',
      Real.rpow_one]
  have hr2 : (∑ a ∈ S, |(w a) ^ (1 - ν)| ^ (1 / (1 - ν))) ^ (1 / (1 - ν))⁻¹ ≤ 1 := by
    have heq : ∑ a ∈ S, |(w a) ^ (1 - ν)| ^ (1 / (1 - ν)) = ∑ a ∈ S, w a := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [abs_of_nonneg (Real.rpow_nonneg (hw a ha) _), ← Real.rpow_mul (hw a ha),
        mul_one_div_cancel h1ν.ne', Real.rpow_one]
    rw [heq, one_div, inv_inv]
    exact Real.rpow_le_one (Finset.sum_nonneg hw) hw1 h1ν.le
  rw [hlhs]
  calc ∑ a ∈ S, (w a * f a) ^ ν * (w a) ^ (1 - ν)
      ≤ (∑ a ∈ S, |(w a * f a) ^ ν| ^ (1 / ν)) ^ (1 / (1 / ν)) *
          (∑ a ∈ S, |(w a) ^ (1 - ν)| ^ (1 / (1 - ν))) ^ (1 / (1 / (1 - ν))) := hhold
    _ = (∑ a ∈ S, w a * f a) ^ ν *
          (∑ a ∈ S, |(w a) ^ (1 - ν)| ^ (1 / (1 - ν))) ^ (1 / (1 - ν))⁻¹ := by
        rw [hr1, one_div (1 / (1 - ν))]
    _ ≤ (∑ a ∈ S, w a * f a) ^ ν * 1 :=
        mul_le_mul_of_nonneg_left hr2
          (Real.rpow_nonneg (Finset.sum_nonneg fun a ha => mul_nonneg (hw a ha) (hf a ha)) _)
    _ = (∑ a ∈ S, w a * f a) ^ ν := mul_one _

/-! ## Section 2: Elementary bounds on `Yrow` and `piB` -/

section prob

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma hcMu_empty_pos {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) :
    0 < SCProb.hcMu G lam (fun _ => false) := by
  have hwt0 : SCProb.hcWeight G lam (fun _ => false) = 1 := by
    unfold SCProb.hcWeight SCProb.occSet
    have hemp : (univ.filter fun _ : V => false = true) = ∅ := by simp
    rw [hemp]
    have hind : IsIndep G (∅ : Finset V) := fun u hu => by simp at hu
    simp [hind]
  have hwtnn : ∀ τ, 0 ≤ SCProb.hcWeight G lam τ := fun τ => by
    unfold SCProb.hcWeight
    split_ifs
    · exact Finset.prod_nonneg fun z _ => hlam z
    · exact le_rfl
  have hZpos : 0 < ∑ τ, SCProb.hcWeight G lam τ := by
    have h1 := Finset.single_le_sum (fun τ _ => hwtnn τ) (mem_univ (fun _ : V => false))
    linarith
  unfold SCProb.hcMu
  rw [hwt0]
  exact div_pos zero_lt_one hZpos

lemma not_both_of_hcMu_pos {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) {a z : V} (hadj : G.Adj a z)
    {τ : V → Bool} (hτ : 0 < SCProb.hcMu G lam τ) : ¬ (τ a = true ∧ τ z = true) := by
  rintro ⟨ha, hz⟩
  have hwtpos : 0 < SCProb.hcWeight G lam τ := by
    by_contra hle
    push Not at hle
    have hZnn : 0 ≤ ∑ σ, SCProb.hcWeight G lam σ :=
      Finset.sum_nonneg fun σ _ => by
        unfold SCProb.hcWeight
        split_ifs
        · exact Finset.prod_nonneg fun v _ => hlam v
        · exact le_rfl
    have h0 : SCProb.hcMu G lam τ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hle hZnn
    linarith
  unfold SCProb.hcWeight at hwtpos
  split_ifs at hwtpos with hind
  · exact hind a (by simp [SCProb.occSet, ha]) z (by simp [SCProb.occSet, hz]) hadj
  · linarith

lemma sRow_mem_Icc {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) {a z : V} (hadj : G.Adj a z) :
    0 ≤ SCCutsPre.sRow (SCProb.hcMu G lam) a z ∧ SCCutsPre.sRow (SCProb.hcMu G lam) a z ≤ 1 := by
  set μ := SCProb.hcMu G lam
  have hμ0 : ∀ τ, 0 ≤ μ τ := SCPositive.hcMu_nonneg G hlam
  have hμ1 : ∑ τ, μ τ = 1 := SCPositive.hcMu_sum_one G hlam
  have hocc0 : ∀ (v : V) τ, 0 ≤ SCCutsPre.occB v τ := fun v τ => by
    unfold SCCutsPre.occB; split_ifs <;> norm_num
  have hocc1 : ∀ (v : V) τ, SCCutsPre.occB v τ ≤ 1 := fun v τ => by
    unfold SCCutsPre.occB; split_ifs <;> norm_num
  have hle : SCCutsPre.Ex μ (SCCutsPre.occB z) ≤ 1 - SCCutsPre.Ex μ (SCCutsPre.occB a) := by
    unfold SCCutsPre.Ex
    rw [← hμ1, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun τ _ => ?_
    rcases (hμ0 τ).lt_or_eq with hp | h0
    · have hnb := not_both_of_hcMu_pos G hlam hadj hp
      have : SCCutsPre.occB z τ ≤ 1 - SCCutsPre.occB a τ := by
        unfold SCCutsPre.occB
        by_cases ha : τ a = true <;> by_cases hz : τ z = true <;> simp_all
      nlinarith [hμ0 τ]
    · rw [← h0]; simp
  have hlt : SCCutsPre.Ex μ (SCCutsPre.occB a) < 1 := by
    unfold SCCutsPre.Ex
    rw [← hμ1]
    refine Finset.sum_lt_sum (fun τ _ => by nlinarith [hμ0 τ, hocc1 a τ])
      ⟨fun _ => false, mem_univ _, ?_⟩
    simp [SCCutsPre.occB]
    exact hcMu_empty_pos G hlam
  have hden : 0 < 1 - SCCutsPre.Ex μ (SCCutsPre.occB a) := by linarith
  have hnum : 0 ≤ SCCutsPre.Ex μ (SCCutsPre.occB z) :=
    Finset.sum_nonneg fun τ _ => mul_nonneg (hμ0 τ) (hocc0 z τ)
  unfold SCCutsPre.sRow
  exact ⟨div_nonneg hnum hden.le, (div_le_one hden).2 hle⟩

lemma abs_Yrow_le_one {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) {a z : V} (hadj : G.Adj a z)
    (σ : V → Bool) : |SCCutsPre.Yrow (SCProb.hcMu G lam) a z σ| ≤ 1 := by
  obtain ⟨h0, h1⟩ := sRow_mem_Icc G hlam hadj
  unfold SCCutsPre.Yrow SCCutsPre.occB
  rw [abs_le]
  by_cases ha : σ a = true <;> by_cases hz : σ z = true <;> simp [ha, hz] <;>
    constructor <;> linarith

lemma abs_condE_le_one {μ : (V → Bool) → ℝ} (hμ : ∀ τ, 0 ≤ μ τ) (B : Finset V)
    {f : (V → Bool) → ℝ} (hf : ∀ τ, |f τ| ≤ 1) (σ : V → Bool) :
    |SCCutsPre.condE μ B f σ| ≤ 1 := by
  unfold SCCutsPre.condE
  have hden0 : 0 ≤ ∑ τ, (if (∀ z ∈ B, τ z = σ z) then μ τ else 0) :=
    Finset.sum_nonneg fun τ _ => by split_ifs <;> [exact hμ τ; exact le_rfl]
  rw [abs_div, abs_of_nonneg hden0]
  refine div_le_one_of_le₀ ?_ hden0
  calc |∑ τ, (if (∀ z ∈ B, τ z = σ z) then μ τ * f τ else 0)|
      ≤ ∑ τ, |if (∀ z ∈ B, τ z = σ z) then μ τ * f τ else 0| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ τ, (if (∀ z ∈ B, τ z = σ z) then μ τ else 0) := by
        refine Finset.sum_le_sum fun τ _ => ?_
        split_ifs
        · rw [abs_mul, abs_of_nonneg (hμ τ)]
          calc μ τ * |f τ| ≤ μ τ * 1 := mul_le_mul_of_nonneg_left (hf τ) (hμ τ)
            _ = μ τ := mul_one _
        · simp

lemma abs_piB_res_le_one {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) (I : Finset V) (a z : V)
    (σ : V → Bool) :
    |piB (SCProb.hcMu G lam) I
      (fun τ => 1 - SCCutsPre.occB a τ - SCCutsPre.occB z τ) σ| ≤ 1 := by
  refine abs_condE_le_one (SCPositive.hcMu_nonneg G hlam) (univ \ I) (fun τ => ?_) σ
  unfold SCCutsPre.occB
  by_cases ha : τ a = true <;> by_cases hz : τ z = true <;> simp [ha, hz]

end prob

/-! ## Section 3: Structure of `batches`, `batAt`, `batOf`, `totLen` -/

/-- Consecutive non-empty batches tiling `[a, b)`. -/
def Contig (a b : ℕ) : List Bat → Prop
  | [] => a = b
  | B :: L => B.start = a ∧ 1 ≤ B.len ∧ Contig (B.start + B.len) b L

lemma Contig.append {a b c : ℕ} {L₁ L₂ : List Bat}
    (h1 : Contig a b L₁) (h2 : Contig b c L₂) : Contig a c (L₁ ++ L₂) := by
  induction L₁ generalizing a with
  | nil => simp only [Contig] at h1; simpa [h1] using h2
  | cons B L ih => exact ⟨h1.1, h1.2.1, ih h1.2.2⟩

lemma Contig.le_end {a b : ℕ} {L : List Bat} (h : Contig a b L) : a ≤ b := by
  induction L generalizing a with
  | nil => simp only [Contig] at h; omega
  | cons B L' ih => obtain ⟨rfl, _, h'⟩ := h; have := ih h'; omega

lemma Contig.head_start {a b : ℕ} {L : List Bat} (h : Contig a b L) (hne : 0 < L.length) :
    L[0].start = a := by
  cases L with
  | nil => simp at hne
  | cons B L' => exact h.1

lemma Contig.len_pos {a b : ℕ} {L : List Bat} (h : Contig a b L) :
    ∀ i (hi : i < L.length), 1 ≤ L[i].len := by
  induction L generalizing a with
  | nil => intro i hi; simp at hi
  | cons B L' ih =>
    intro i hi
    cases i with
    | zero => exact h.2.1
    | succ i' => exact ih h.2.2 i' (by simpa using hi)

lemma Contig.step {a b : ℕ} {L : List Bat} (h : Contig a b L) :
    ∀ i (hi : i + 1 < L.length), L[i].start + L[i].len = L[i + 1].start := by
  induction L generalizing a with
  | nil => intro i hi; simp at hi
  | cons B L' ih =>
    intro i hi
    cases i with
    | zero =>
      have hne : 0 < L'.length := by simpa using hi
      simpa using (h.2.2.head_start hne).symm
    | succ i' => exact ih h.2.2 i' (by simpa using hi)

lemma Contig.add_len_le_end {a b : ℕ} {L : List Bat} (h : Contig a b L) :
    ∀ i (hi : i < L.length), L[i].start + L[i].len ≤ b := by
  induction L generalizing a with
  | nil => intro i hi; simp at hi
  | cons B L' ih =>
    intro i hi
    cases i with
    | zero => exact h.2.2.le_end
    | succ i' => exact ih h.2.2 i' (by simpa using hi)

lemma Contig.mono_start {a b : ℕ} {L : List Bat} (h : Contig a b L) :
    ∀ {i j : ℕ} (hi : i < L.length) (hj : j < L.length), i ≤ j → L[i].start ≤ L[j].start := by
  intro i j hi hj hij
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this; exact le_rfl
  | succ j' ih =>
    rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have hj' : j' < L.length := by omega
      have hstep := h.step j' hj
      have := ih hj' (by omega)
      omega

lemma Contig.add_len_le_start {a b : ℕ} {L : List Bat} (h : Contig a b L)
    {i j : ℕ} (hi : i < L.length) (hj : j < L.length) (hlt : i < j) :
    L[i].start + L[i].len ≤ L[j].start := by
  have hi1 : i + 1 < L.length := by omega
  rw [h.step i hi1]
  exact h.mono_start hi1 hj (by omega)

lemma Contig.lt_of_start_lt {a b : ℕ} {L : List Bat} (h : Contig a b L)
    {i j : ℕ} (hi : i < L.length) (hj : j < L.length) (hlt : L[i].start < L[j].start) : i < j := by
  by_contra hge
  have := h.mono_start hj hi (by omega)
  omega

lemma Contig.le_of_start_lt_add_len {a b : ℕ} {L : List Bat} (h : Contig a b L)
    {i j : ℕ} (hi : i < L.length) (hj : j < L.length)
    (hlt : L[i].start < L[j].start + L[j].len) : i ≤ j := by
  by_contra hgt
  have := h.add_len_le_start hj hi (by omega)
  omega

lemma Contig.exists_covering {a b : ℕ} {L : List Bat} (h : Contig a b L)
    {t : ℕ} (hta : a ≤ t) (htb : t < b) :
    ∃ k, ∃ hk : k < L.length, L[k].start ≤ t ∧ t < L[k].start + L[k].len := by
  induction L generalizing a with
  | nil => simp only [Contig] at h; omega
  | cons B L' ih =>
    obtain ⟨hstart, _, htail⟩ := h
    by_cases hlt : t < B.start + B.len
    · exact ⟨0, by simp, by show B.start ≤ t; omega, hlt⟩
    · obtain ⟨k, hk, h1, h2⟩ := ih htail (by omega)
      exact ⟨k + 1, by simpa using hk, h1, h2⟩

lemma Contig.sum_range_eq_Ico {a b : ℕ} {L : List Bat} (h : Contig a b L) (f : ℕ → ℝ) :
    ∑ k ∈ range L.length, ∑ j ∈ range (L.getD k ⟨0, 0, 0, 0, true⟩).len,
        f ((L.getD k ⟨0, 0, 0, 0, true⟩).start + j) =
      ∑ s ∈ Ico a b, f s := by
  induction L generalizing a with
  | nil => simp only [Contig] at h; simp [h]
  | cons B L' ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    have h0 : (B :: L').getD 0 ⟨0, 0, 0, 0, true⟩ = B := rfl
    have hs : ∀ k, (B :: L').getD (k + 1) ⟨0, 0, 0, 0, true⟩ = L'.getD k ⟨0, 0, 0, 0, true⟩ :=
      fun _ => rfl
    simp_rw [h0, hs]
    rw [ih h.2.2, add_comm]
    have hBsum : ∑ j ∈ range B.len, f (B.start + j) = ∑ s ∈ Ico B.start (B.start + B.len), f s := by
      refine Finset.sum_bij (fun j _ => B.start + j) (fun j hj => by
        rw [mem_range] at hj; rw [mem_Ico]; omega)
        (fun j₁ _ j₂ _ heq => by omega)
        (fun s hs => by rw [mem_Ico] at hs; exact ⟨s - B.start, mem_range.2 (by omega), by omega⟩)
        (fun _ _ => rfl)
    have hstart : B.start = a := h.1
    rw [hBsum, ← hstart]
    exact Finset.sum_Ico_consecutive f (Nat.le_add_right _ _) h.2.2.le_end

lemma blkStart_zero {K NB : ℕ} (θ : RPar K NB) : blkStart θ 0 = 0 := by
  unfold blkStart; simp

lemma blkStart_succ {K NB : ℕ} (θ : RPar K NB) (h : Fin K) :
    blkStart θ (h.1 + 1) = blkStart θ h.1 + θ.1 h := by
  unfold blkStart
  have h1 : ∀ h' : Fin K,
      (if h'.1 < h.1 + 1 then θ.1 h' else 0) =
        (if h'.1 < h.1 then θ.1 h' else 0) + (if h' = h then θ.1 h' else 0) := by
    intro h'
    by_cases heq : h' = h
    · subst heq; simp
    · have hne : h'.1 ≠ h.1 := fun hc => heq (Fin.ext hc)
      by_cases hlt : h'.1 < h.1
      · have hlt' : h'.1 < h.1 + 1 := by omega
        simp [hlt, hlt', heq]
      · have hlt' : ¬ h'.1 < h.1 + 1 := by omega
        simp [hlt, hlt', heq]
  simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

lemma blkStart_mono {K NB : ℕ} (θ : RPar K NB) {h₁ h₂ : ℕ} (hle : h₁ ≤ h₂) :
    blkStart θ h₁ ≤ blkStart θ h₂ := by
  unfold blkStart
  refine Finset.sum_le_sum fun h' _ => ?_
  split_ifs <;> omega

lemma blkStart_le_totLen {K NB : ℕ} (θ : RPar K NB) {h : ℕ} (hh : h ≤ K) :
    blkStart θ h ≤ totLen θ := blkStart_mono θ hh

lemma blockBats_contig {K NB : ℕ} (R : ℕ) (hR : 1 ≤ R) (θ : RPar K NB)
    (h : Fin K) (hℓ : 1 ≤ θ.1 h) :
    Contig (blkStart θ h.1) (blkStart θ h.1 + θ.1 h)
      ((List.range (nbIn R (θ.1 h))).map (fun b =>
        ⟨h.1, blkStart θ h.1 + b * R, min R (θ.1 h - b * R), depAt θ R h b,
          decide (b + 1 = nbIn R (θ.1 h))⟩)) := by
  set ℓ := θ.1 h
  set m := nbIn R ℓ
  have hm_ge : ℓ ≤ m * R := by
    have hdiv : R * m + (ℓ + R - 1) % R = ℓ + R - 1 := Nat.div_add_mod (ℓ + R - 1) R
    have hmod : (ℓ + R - 1) % R < R := Nat.mod_lt _ (by omega)
    have hcomm : R * m = m * R := mul_comm _ _
    omega
  have hstep : ∀ r ≤ m,
      Contig (blkStart θ h.1) (blkStart θ h.1 + min (r * R) ℓ)
        ((List.range r).map (fun b =>
          ⟨h.1, blkStart θ h.1 + b * R, min R (ℓ - b * R), depAt θ R h b,
            decide (b + 1 = m)⟩)) := by
    intro r
    induction r with
    | zero => intro _; simp [Contig]
    | succ r ih =>
      intro hr
      have hrlt : r * R < ℓ := by
        have h2 : (r + 1) * R ≤ ℓ + R - 1 := (Nat.le_div_iff_mul_le (by omega)).1 hr
        have : (r + 1) * R = r * R + R := by ring
        omega
      rw [List.range_succ, List.map_append]
      have hih := ih (by omega)
      rw [min_eq_left (Nat.le_of_lt hrlt)] at hih
      refine hih.append ?_
      simp only [List.map_cons, List.map_nil, Contig, true_and]
      refine ⟨by omega, ?_⟩
      have : (r + 1) * R = r * R + R := by ring
      omega
  have hfin := hstep m le_rfl
  rwa [min_eq_right hm_ge] at hfin

lemma batches_contig {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) :
    Contig 0 (totLen θ) (batches R θ) := by
  have hlen_pos : ∀ h : Fin K, 1 ≤ θ.1 h := by
    intro h
    have h1 : θ.1 ∈ Fintype.piFinset (fun _ : Fin K => lenSet c0 R) := (Finset.mem_product.1 hθ).1
    have h2 : θ.1 h ∈ lenSet c0 R := (Fintype.mem_piFinset.1 h1) h
    have h3 : ⌈5 * (R : ℝ) / c0⌉₊ ≤ θ.1 h := (Finset.mem_Icc.1 (Finset.mem_filter.1 h2).1).1
    have h5 : 0 < ⌈5 * (R : ℝ) / c0⌉₊ := Nat.ceil_pos.2 (by positivity)
    omega
  let f : Fin K → List Bat := fun h =>
    (List.range (nbIn R (θ.1 h))).map (fun b =>
      ⟨h.1, blkStart θ h.1 + b * R, min R (θ.1 h - b * R), depAt θ R h b,
        decide (b + 1 = nbIn R (θ.1 h))⟩)
  have hpref : ∀ n (hn : n ≤ K), Contig 0 (blkStart θ n) (((List.finRange K).take n).flatMap f) := by
    intro n
    induction n with
    | zero => intro _; simp [Contig, blkStart_zero]
    | succ n ih =>
      intro hn
      have hn' : n < K := by omega
      have htake : (List.finRange K).take (n + 1) =
          (List.finRange K).take n ++ [⟨n, hn'⟩] := by
        apply List.ext_getElem
        · simp [Nat.min_eq_left (by omega : n + 1 ≤ K), Nat.min_eq_left (by omega : n ≤ K)]
        · intro i h1 h2
          by_cases hin : i < n
          · rw [List.getElem_take, List.getElem_append_left (by simp; omega), List.getElem_take]
          · have hi : i = n := by simp at h1; omega
            rw [List.getElem_take, List.getElem_append_right (by simp; omega)]
            simp [hi, Nat.min_eq_left (by omega : n ≤ K)]
      rw [htake, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        blkStart_succ θ ⟨n, hn'⟩]
      exact (ih (by omega)).append (blockBats_contig R hR θ ⟨n, hn'⟩ (hlen_pos ⟨n, hn'⟩))
  have hK := hpref K le_rfl
  rwa [List.take_of_length_le (by simp)] at hK

lemma batAt_eq_getElem {K NB : ℕ} (R : ℕ) (θ : RPar K NB) {k : ℕ} (hk : k < nBat R θ) :
    batAt R θ k = (batches R θ)[k] := by
  unfold batAt; exact List.getD_eq_getElem _ _ hk

lemma batAt_bounds {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {k : ℕ} (hk : k < nBat R θ) :
    1 ≤ (batAt R θ k).len ∧ (batAt R θ k).len ≤ R ∧
      2 * R ≤ (batAt R θ k).dep ∧ (batAt R θ k).dep ≤ 3 * R ∧
      (batAt R θ k).blk < K ∧ blkStart θ (batAt R θ k).blk ≤ (batAt R θ k).start := by
  have hmem : batAt R θ k ∈ batches R θ := by
    rw [batAt_eq_getElem R θ hk]; exact List.getElem_mem hk
  have hlen1 : 1 ≤ (batAt R θ k).len := by
    rw [batAt_eq_getElem R θ hk]
    exact (batches_contig hc0 hR hθ).len_pos k hk
  unfold batches at hmem
  rw [List.mem_flatMap] at hmem
  obtain ⟨h, _, hbmem⟩ := hmem
  rw [List.mem_map] at hbmem
  obtain ⟨b, _, hBeq⟩ := hbmem
  rw [← hBeq] at hlen1 ⊢
  refine ⟨hlen1, Nat.min_le_left _ _, ?_, ?_, h.2, Nat.le_add_right _ _⟩
  · unfold depAt
    split_ifs with hb
    · have h2 : θ.2 ∈ Fintype.piFinset
          (fun _ : Fin K => Fintype.piFinset (fun _ : Fin (nbMax c0) => depSet R)) :=
        (Finset.mem_product.1 hθ).2
      exact (Finset.mem_Icc.1 ((Fintype.mem_piFinset.1 ((Fintype.mem_piFinset.1 h2) h)) ⟨b, hb⟩)).1
    · dsimp only; omega
  · unfold depAt
    split_ifs with hb
    · have h2 : θ.2 ∈ Fintype.piFinset
          (fun _ : Fin K => Fintype.piFinset (fun _ : Fin (nbMax c0) => depSet R)) :=
        (Finset.mem_product.1 hθ).2
      exact (Finset.mem_Icc.1 ((Fintype.mem_piFinset.1 ((Fintype.mem_piFinset.1 h2) h)) ⟨b, hb⟩)).2
    · dsimp only; omega

lemma batOf_eq {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {k' s : ℕ} (hk' : k' < nBat R θ)
    (hs1 : (batAt R θ k').start ≤ s) (hs2 : s < (batAt R θ k').start + (batAt R θ k').len) :
    batOf R θ s = k' := by
  have hc := batches_contig hc0 hR hθ
  let L := batches R θ
  have hk'L : k' < L.length := hk'
  have hget : L[k']'hk'L = batAt R θ k' := (batAt_eq_getElem R θ hk').symm
  have hs1' : (L[k']'hk'L).start ≤ s := by rw [hget]; exact hs1
  have hs2' : s < (L[k']'hk'L).start + (L[k']'hk'L).len := by rw [hget]; exact hs2
  set p : Bat → Bool := fun B => decide (B.start ≤ s)
  have htake : ∀ B ∈ L.take (k' + 1), p B = true := by
    intro B hB
    rw [List.mem_iff_getElem] at hB
    obtain ⟨j, hj, rfl⟩ := hB
    rw [List.length_take] at hj
    have hjL : j < L.length := by omega
    rw [List.getElem_take]
    have hle : L[j].start ≤ L[k'].start := hc.mono_start hjL hk'L (by omega)
    simp only [p, decide_eq_true_eq]; omega
  have hdrop : ∀ B ∈ L.drop (k' + 1), p B = false := by
    intro B hB
    rw [List.mem_iff_getElem] at hB
    obtain ⟨j, hj, rfl⟩ := hB
    rw [List.length_drop] at hj
    have hjL : k' + 1 + j < L.length := by omega
    rw [List.getElem_drop]
    have hlt : L[k'].start + L[k'].len ≤ L[k' + 1 + j].start :=
      hc.add_len_le_start hk'L hjL (by omega)
    simp only [p, decide_eq_false_iff_not]; omega
  have hflt : L.filter p = L.take (k' + 1) := by
    conv_lhs => rw [← List.take_append_drop (k' + 1) L]
    rw [List.filter_append, List.filter_eq_self.2 htake,
      List.filter_eq_nil_iff.2 (fun B hB => by simp [hdrop B hB]), List.append_nil]
  unfold batOf
  change (L.filter p).length - 1 = k'
  rw [hflt, List.length_take, Nat.min_eq_left (by omega : k' + 1 ≤ L.length)]
  omega

lemma totLen_le_Bc_mul_R {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) :
    totLen θ ≤ Bc c0 K * R := by
  have h1 : ∀ h : Fin K, (θ.1 h : ℝ) ≤ 10 * (R : ℝ) / c0 := by
    intro h
    have hm1 : θ.1 ∈ Fintype.piFinset (fun _ : Fin K => lenSet c0 R) := (Finset.mem_product.1 hθ).1
    have hm2 : θ.1 h ∈ lenSet c0 R := (Fintype.mem_piFinset.1 hm1) h
    have hm3 : θ.1 h ≤ ⌊10 * (R : ℝ) / c0⌋₊ := (Finset.mem_Icc.1 (Finset.mem_filter.1 hm2).1).2
    exact (Nat.cast_le.2 hm3).trans (Nat.floor_le (by positivity))
  have hsum : (totLen θ : ℝ) ≤ (K : ℝ) * (10 * (R : ℝ) / c0) := by
    unfold totLen blkStart
    have hif : ∀ h : Fin K, (if (h : ℕ) < K then θ.1 h else 0) = θ.1 h :=
      fun h => if_pos h.2
    simp_rw [hif]
    push_cast
    calc ∑ h : Fin K, (θ.1 h : ℝ)
        ≤ ∑ _h : Fin K, (10 * (R : ℝ) / c0) := Finset.sum_le_sum fun h _ => h1 h
      _ = (K : ℝ) * (10 * (R : ℝ) / c0) := by simp
  have hB : (K : ℝ) * (10 * (R : ℝ) / c0) ≤ (Bc c0 K : ℝ) * (R : ℝ) := by
    unfold Bc
    have hceil : 11 * (K : ℝ) / c0 ≤ (⌈11 * (K : ℝ) / c0⌉₊ : ℝ) := Nat.le_ceil _
    have h10 : 10 * (K : ℝ) / c0 ≤ (⌈11 * (K : ℝ) / c0⌉₊ : ℝ) + 10 := by
      have h10_11 : 10 * (K : ℝ) / c0 ≤ 11 * (K : ℝ) / c0 :=
        div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) K]) hc0.le
      linarith
    push_cast
    calc (K : ℝ) * (10 * (R : ℝ) / c0)
        = (10 * (K : ℝ) / c0) * (R : ℝ) := by ring
      _ ≤ ((⌈11 * (K : ℝ) / c0⌉₊ : ℝ) + 10) * (R : ℝ) :=
          mul_le_mul_of_nonneg_right h10 (Nat.cast_nonneg R)
  exact_mod_cast hsum.trans hB

lemma sum_batches_eq_range {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) (f : ℕ → ℝ) :
    ∑ k ∈ range (nBat R θ), ∑ j ∈ range (batAt R θ k).len, f ((batAt R θ k).start + j) =
      ∑ s ∈ range (totLen θ), f s := by
  have hc := batches_contig hc0 hR hθ
  have h := hc.sum_range_eq_Ico f
  rw [Nat.Ico_zero_eq_range] at h
  rw [← h]
  unfold nBat
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k < (batches R θ).length := mem_range.1 hk
  have heq : batAt R θ k = (batches R θ).getD k ⟨0, 0, 0, 0, true⟩ := by
    rw [batAt_eq_getElem R θ hk', List.getD_eq_getElem _ _ hk']
  rw [heq]

/-! ## Section 4: Route prefixes, `rtPre`, `extSet`, prefix independence, `greenLen` -/

section routes

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma rtPre_props {a₀ x : V} {M : ℕ} {u : List V} (hu : u ∈ rtPre G a₀ x M) :
    u.head? = some x ∧ u.Nodup ∧ u.IsChain G.Adj ∧ u.length = M + 1 ∧ a₀ ∉ u := by
  rw [rtPre, Finset.mem_filter, Walks.mem_pfrom] at hu
  exact ⟨hu.1.1, hu.1.2.1, hu.1.2.2, hu.2.1, hu.2.2⟩

lemma rtPre_take {a₀ x : V} {M t : ℕ} (ht : t ≤ M) {u : List V} (hu : u ∈ rtPre G a₀ x M) :
    u.take (t + 1) ∈ rtPre G a₀ x t := by
  obtain ⟨hh, hnd, hch, hlen, ha0⟩ := rtPre_props G hu
  rw [rtPre, Finset.mem_filter, Walks.mem_pfrom]
  refine ⟨⟨?_, hnd.take, hch.take (t + 1)⟩, ?_, fun hm => ha0 (List.mem_of_mem_take hm)⟩
  · rw [List.head?_take, if_neg (by omega)]; exact hh
  · rw [List.length_take, hlen]; omega

lemma vtx_eq_getElem {x : V} {u : List V} {t : ℕ} (ht : t < u.length) :
    vtx x u t = u[t] := List.getD_eq_getElem u x ht

lemma prd_eq_getElem {a₀ : V} {u : List V} {t : ℕ} (ht0 : 1 ≤ t) (ht : t - 1 < u.length) :
    prd a₀ u t = u[t - 1] := by
  unfold prd; rw [if_neg (by omega)]; exact List.getD_eq_getElem u a₀ ht

lemma vtx_zero_eq {x : V} {u : List V} (hh : u.head? = some x) : vtx x u 0 = x := by
  cases u with
  | nil => simp at hh
  | cons v vs => simp only [List.head?_cons, Option.some.injEq] at hh; simp [vtx, hh]

lemma vtx_eq_getLastD {a₀ x : V} {t : ℕ} {u : List V} (hu : u ∈ rtPre G a₀ x t) :
    vtx x u t = u.getLastD x := by
  have hlen := (rtPre_props G hu).2.2.2.1
  unfold vtx
  rw [List.getD_eq_getElem _ _ (by omega), List.getLastD_eq_getLast?,
    List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
  simp [hlen]

lemma rtPre_adj_prd_vtx {a₀ x : V} (hadj : G.Adj a₀ x) {M : ℕ} {u : List V}
    (hu : u ∈ rtPre G a₀ x M) {t : ℕ} (ht : t ≤ M) :
    G.Adj (prd a₀ u t) (vtx x u t) := by
  obtain ⟨hh, _, hch, hlen, _⟩ := rtPre_props G hu
  cases t with
  | zero => rw [vtx_zero_eq hh]; simpa [prd] using hadj
  | succ t' =>
    rw [prd_eq_getElem (by omega) (by omega), vtx_eq_getElem (by omega)]
    exact List.isChain_iff_getElem.1 hch t' (by omega)

lemma rtPre_next_mem_kidsF {a₀ x : V} {M : ℕ} {u : List V}
    (hu : u ∈ rtPre G a₀ x M) {t : ℕ} (ht : t < M) :
    vtx x u (t + 1) ∈ kidsF G (prd a₀ u t) (vtx x u t) := by
  obtain ⟨_, hnd, hch, hlen, ha0⟩ := rtPre_props G hu
  unfold kidsF
  rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset]
  refine ⟨?_, ?_⟩
  · cases t with
    | zero =>
      rw [vtx_eq_getElem (by omega)]
      simp only [prd, ↓reduceIte]
      intro heq
      exact ha0 (heq ▸ List.getElem_mem (by omega))
    | succ t' =>
      rw [vtx_eq_getElem (by omega), prd_eq_getElem (by omega) (by omega)]
      intro heq
      have := (List.nodup_iff_injective_getElem.1 hnd) (a₁ := ⟨t' + 2, by omega⟩)
        (a₂ := ⟨t', by omega⟩) heq
      simp at this
  · rw [vtx_eq_getElem (by omega), vtx_eq_getElem (by omega)]
    exact List.isChain_iff_getElem.1 hch t (by omega)

lemma rtPre_card_le_pow {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1) {a₀ x : V} (hadj : G.Adj a₀ x)
    (s : ℕ) : (rtPre G a₀ x s).card ≤ d ^ s := by
  induction s with
  | zero =>
    have hsub : rtPre G a₀ x 0 ⊆ {[x]} := by
      intro u hu
      obtain ⟨hh, _, _, hlen, _⟩ := rtPre_props G hu
      cases u with
      | nil => simp at hlen
      | cons v vs =>
        cases vs with
        | nil =>
          simp only [List.head?_cons, Option.some.injEq] at hh
          simp [hh]
        | cons _ _ => simp at hlen
    exact (Finset.card_le_card hsub).trans (by simp)
  | succ s ih =>
    have hsub : rtPre G a₀ x (s + 1) ⊆
        (rtPre G a₀ x s).biUnion (fun u =>
          (kidsF G (prd a₀ u s) (vtx x u s)).image (fun z => u ++ [z])) := by
      intro u hu
      have hpre : u.take (s + 1) ∈ rtPre G a₀ x s := rtPre_take G (by omega) hu
      have hlen := (rtPre_props G hu).2.2.2.1
      have hnext : vtx x u (s + 1) ∈ kidsF G (prd a₀ u s) (vtx x u s) :=
        rtPre_next_mem_kidsF G hu (by omega)
      have hpeq : prd a₀ (u.take (s + 1)) s = prd a₀ u s := by
        cases s with
        | zero => simp [prd]
        | succ s' =>
          rw [prd_eq_getElem (by omega) (by rw [List.length_take]; omega),
            prd_eq_getElem (by omega) (by omega), List.getElem_take]
      have hveq : vtx x (u.take (s + 1)) s = vtx x u s := by
        rw [vtx_eq_getElem (by rw [List.length_take]; omega),
          vtx_eq_getElem (by omega), List.getElem_take]
      rw [Finset.mem_biUnion]
      refine ⟨u.take (s + 1), hpre, Finset.mem_image.2 ⟨vtx x u (s + 1), ?_, ?_⟩⟩
      · rwa [hpeq, hveq]
      · rw [vtx_eq_getElem (by omega)]
        apply List.ext_getElem
        · simp [hlen]
        · intro i h1 h2
          by_cases hi : i < s + 1
          · rw [List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take]
          · have hi' : i = s + 1 := by omega
            subst hi'
            rw [List.getElem_append_right (by rw [List.length_take]; omega)]
            simp [Nat.min_eq_left (by omega : s + 1 ≤ u.length)]
    have hkids : ∀ u ∈ rtPre G a₀ x s, (kidsF G (prd a₀ u s) (vtx x u s)).card ≤ d := by
      intro u hu
      have hadj' : G.Adj (vtx x u s) (prd a₀ u s) := (rtPre_adj_prd_vtx G hadj hu le_rfl).symm
      unfold kidsF
      rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G _ _).2 hadj'),
        SimpleGraph.card_neighborFinset_eq_degree]
      have := hdeg (vtx x u s); omega
    calc (rtPre G a₀ x (s + 1)).card
        ≤ ((rtPre G a₀ x s).biUnion (fun u =>
            (kidsF G (prd a₀ u s) (vtx x u s)).image (fun z => u ++ [z]))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ u ∈ rtPre G a₀ x s, ((kidsF G (prd a₀ u s) (vtx x u s)).image (fun z => u ++ [z])).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ u ∈ rtPre G a₀ x s, d :=
          Finset.sum_le_sum fun u hu => (Finset.card_image_le).trans (hkids u hu)
      _ = (rtPre G a₀ x s).card * d := by simp
      _ ≤ d ^ s * d := Nat.mul_le_mul_right d ih
      _ = d ^ (s + 1) := by ring

lemma greenLen_eq_sum_pl (d k : ℕ) (x y : V) :
    Walks.greenLen G d k x y =
      ∑ _γ ∈ (Walks.pl G x y).filter (fun γ => γ.length = k + 1), ((d : ℝ)⁻¹) ^ k := by
  unfold Walks.greenLen
  rw [Finset.sum_filter,
    Walks.sum_path_eq_sum_live G (fun n => if n = k then ((d : ℝ)⁻¹) ^ n else 0) x y]
  change ∑ γ ∈ Walks.pl G x y, (if γ.length - 1 = k then ((d : ℝ)⁻¹) ^ (γ.length - 1) else 0) = _
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  have hne : γ ≠ [] := Walks.ne_nil_of_head (Walks.mem_pl.1 hγ).1
  have hpos : 1 ≤ γ.length := List.length_pos_iff.2 hne
  by_cases hk : γ.length = k + 1
  · rw [if_pos (by omega), if_pos hk, show γ.length - 1 = k by omega]
  · rw [if_neg (by omega), if_neg hk]

lemma sum_pfrom_len_eq_greenLen (d k : ℕ) (x : V) (h : V → ℝ) :
    ∑ γ ∈ (Walks.pfrom G x).filter (fun γ => γ.length = k + 1),
        ((d : ℝ)⁻¹) ^ k * h (γ.getLastD x) =
      ∑ z, Walks.greenLen G d k x z * h z := by
  rw [Finset.sum_filter, Walks.sum_pfrom (G := G) x]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [greenLen_eq_sum_pl G d k x z, Finset.sum_mul, Finset.sum_filter]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  have hlast : γ.getLastD x = z := by
    rw [Walks.pl_eq_filter] at hγ
    exact (Finset.mem_filter.1 hγ).2
  rw [hlast]

lemma sum_rtPre_le_greenLen (d s : ℕ) (a₀ x : V) {f : V → ℝ} (hf : ∀ z, 0 ≤ f z) :
    ∑ u ∈ rtPre G a₀ x s, ((d : ℝ)⁻¹) ^ s * f (vtx x u s) ≤
      ∑ z, Walks.greenLen G d s x z * f z := by
  rw [← sum_pfrom_len_eq_greenLen G d s x f]
  have hcongr : ∑ u ∈ rtPre G a₀ x s, ((d : ℝ)⁻¹) ^ s * f (vtx x u s) =
      ∑ u ∈ rtPre G a₀ x s, ((d : ℝ)⁻¹) ^ s * f (u.getLastD x) :=
    Finset.sum_congr rfl fun u hu => by rw [vtx_eq_getLastD G hu]
  rw [hcongr]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun u _ _ => mul_nonneg (by positivity) (hf _))
  intro u hu
  rw [rtPre, Finset.mem_filter] at hu
  exact Finset.mem_filter.2 ⟨hu.1, hu.2.1⟩

lemma sum_rtPre_extSet_le (a₀ x : V) (s j : ℕ) {f : List V → ℝ} (hf : ∀ u'', 0 ≤ f u'') :
    ∑ u ∈ rtPre G a₀ x s, ∑ u'' ∈ extSet G a₀ x u j, f u'' ≤
      ∑ u'' ∈ rtPre G a₀ x (s + j), f u'' := by
  have hdisj : Set.PairwiseDisjoint (rtPre G a₀ x s : Set (List V)) (fun u => extSet G a₀ x u j) := by
    intro u₁ hu₁ u₂ hu₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro u'' hm₁ hm₂
    have hp₁ : u₁ <+: u'' := (Finset.mem_filter.1 hm₁).2
    have hp₂ : u₂ <+: u'' := (Finset.mem_filter.1 hm₂).2
    have hl₁ : u₁.length = s + 1 := (rtPre_props G hu₁).2.2.2.1
    have hl₂ : u₂.length = s + 1 := (rtPre_props G hu₂).2.2.2.1
    have heq : u₁ = u₂ := by
      have e1 : u''.take (s + 1) = u₁ := by
        obtain ⟨r, rfl⟩ := hp₁; simp [hl₁]
      have e2 : u''.take (s + 1) = u₂ := by
        obtain ⟨r, rfl⟩ := hp₂; simp [hl₂]
      exact e1.symm.trans e2
    exact hne heq
  rw [← Finset.sum_biUnion hdisj]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun u'' _ _ => hf u'')
  intro u'' hu''
  rw [Finset.mem_biUnion] at hu''
  obtain ⟨u, hu, hm⟩ := hu''
  have hlen : u.length = s + 1 := (rtPre_props G hu).2.2.2.1
  have hm' := (Finset.mem_filter.1 hm).1
  simpa [hlen] using hm'

-- Prefix independence lemmas

lemma vtx_prefix_eq {x : V} {u₁ u₂ : List V} (hp : u₁ <+: u₂) {s : ℕ} (hs : s < u₁.length) :
    vtx x u₁ s = vtx x u₂ s := by
  obtain ⟨r, rfl⟩ := hp
  rw [vtx_eq_getElem hs, vtx_eq_getElem (by simp; omega), List.getElem_append_left hs]

lemma prd_prefix_eq {a₀ : V} {u₁ u₂ : List V} (hp : u₁ <+: u₂) {s : ℕ} (hs : s ≤ u₁.length) :
    prd a₀ u₁ s = prd a₀ u₂ s := by
  cases s with
  | zero => simp [prd]
  | succ s' =>
    obtain ⟨r, rfl⟩ := hp
    rw [prd_eq_getElem (by omega) (by omega), prd_eq_getElem (by omega) (by simp; omega),
      List.getElem_append_left (by omega)]

lemma retInt_prefix_eq {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {a₀ x : V} {u₁ u₂ : List V}
    (hp : u₁ <+: u₂) {k : ℕ} (hk : k < nBat R θ) (hstart : (batAt R θ k).start < u₁.length) :
    retInt G R θ a₀ x u₁ k = retInt G R θ a₀ x u₂ k := by
  have hc := batches_contig hc0 hR hθ
  unfold retInt
  refine Finset.biUnion_congr rfl fun k' hk' => ?_
  have hk'lt : k' < k := mem_range.1 hk'
  have hk'n : k' < nBat R θ := by omega
  have hle : (batAt R θ k').start + (batAt R θ k').len ≤ (batAt R θ k).start := by
    rw [batAt_eq_getElem R θ hk'n, batAt_eq_getElem R θ hk]
    exact hc.add_len_le_start hk'n hk hk'lt
  rw [prd_prefix_eq hp (by omega), vtx_prefix_eq hp (by omega),
    prd_prefix_eq hp (by omega), vtx_prefix_eq hp (by omega)]

lemma bInt_prefix_eq {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {a₀ x : V} {u₁ u₂ : List V}
    (hp : u₁ <+: u₂) {k : ℕ} (hk : k < nBat R θ) (hstart : (batAt R θ k).start < u₁.length) :
    bInt G R θ a₀ x u₁ k = bInt G R θ a₀ x u₂ k := by
  unfold bInt
  rw [retInt_prefix_eq G hc0 hR hθ hp hk hstart,
    prd_prefix_eq hp (by omega), vtx_prefix_eq hp (by omega)]

lemma chkAt_prefix_iff {d : ℕ} {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {W : V → ℝ} {O : Finset V} {a₀ x : V}
    {u₁ u₂ : List V} (hp : u₁ <+: u₂) {k : ℕ} (hk : k < nBat R θ)
    (hstart : (batAt R θ k).start < u₁.length) :
    chkAt G d c0 W O R θ a₀ x u₁ k ↔ chkAt G d c0 W O R θ a₀ x u₂ k := by
  have htake : u₁.take ((batAt R θ k).start + 1) = u₂.take ((batAt R θ k).start + 1) := by
    obtain ⟨r, rfl⟩ := hp
    rw [List.take_append_of_le_length (by omega)]
  unfold chkAt chkPre
  rw [htake, prd_prefix_eq hp (by omega), vtx_prefix_eq hp (by omega),
    retInt_prefix_eq G hc0 hR hθ hp hk hstart]

lemma stepF_prefix_eq {d : ℕ} {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {lam : V → ℝ} {a₀ x : V}
    {u₁ u₂ : List V} (hp : u₁ <+: u₂) {s : ℕ} (hs : s < totLen θ) (hs1 : s + 1 < u₁.length)
    (σ : V → Bool) :
    stepF G d lam R θ a₀ x u₁ s σ = stepF G d lam R θ a₀ x u₂ s σ := by
  have hc := batches_contig hc0 hR hθ
  obtain ⟨k', hk', hst, hend⟩ := hc.exists_covering (Nat.zero_le s) hs
  have hk'n : k' < nBat R θ := hk'
  have hbof : batOf R θ s = k' := by
    refine batOf_eq hc0 hR hθ hk'n ?_ ?_
    · rw [batAt_eq_getElem R θ hk'n]; exact hst
    · rw [batAt_eq_getElem R θ hk'n]; exact hend
  have hst' : (batAt R θ k').start < u₁.length := by
    rw [batAt_eq_getElem R θ hk'n]; omega
  unfold stepF
  rw [hbof, bInt_prefix_eq G hc0 hR hθ hp hk'n hst',
    prd_prefix_eq hp (by omega), vtx_prefix_eq hp (by omega), vtx_prefix_eq hp hs1]

lemma partP_prefix_eq {d : ℕ} {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {lam : V → ℝ} {a₀ x : V}
    {u₁ u₂ : List V} (hp : u₁ <+: u₂) {t₀ t₁ : ℕ} (ht₁ : t₁ ≤ totLen θ) (hu₁ : t₁ < u₁.length)
    (σ : V → Bool) :
    partP G d lam R θ a₀ x u₁ t₀ t₁ σ = partP G d lam R θ a₀ x u₂ t₀ t₁ σ := by
  unfold partP
  refine Finset.prod_congr rfl fun s hs => ?_
  have hs' := (Finset.mem_Ico.1 hs).2
  exact stepF_prefix_eq G hc0 hR hθ hp (by omega) (by omega) σ

end routes

/-! ## Section 5: Sandwich bound on `T0Ref` via `SCAngSSM` -/

/-- Normalized reference message `(p - x) / (1 - p)` with `p = 1/d`. -/
def normMsg (d : ℕ) (x : ℝ) : ℝ := ((d : ℝ)⁻¹ - x) / (1 - (d : ℝ)⁻¹)

lemma sandI_antitone' {d : ℕ} (hd : 2 ≤ d) {h h' : ℕ} (hh : 1 ≤ h) (hle : h ≤ h') :
    SCAng.sandI d h' ⊆ SCAng.sandI d h := by
  induction h' with
  | zero => omega
  | succ m ih =>
    rcases le_or_gt h m with hm | hm
    · exact (SCAng.sand_nested hd (by omega)).trans (ih hm)
    · have : h = m + 1 := by omega
      subst this; exact Set.Subset.rfl

lemma sandI_mem_unit {d : ℕ} (hd : 2 ≤ d) {h : ℕ} {p : ℝ} (hp : p ∈ SCAng.sandI d h) :
    0 ≤ p ∧ p ≤ 1 := by
  have ha := SCAng.iter_mem hd h
  have hb := SCAng.iter_mem hd (h - 1)
  unfold SCAng.sandI Set.uIcc at hp
  exact ⟨le_trans (le_min ha.1 hb.1) hp.1, le_trans hp.2 (max_le ha.2 hb.2)⟩

lemma abs_sub_le_of_mem_uIcc {a b x y : ℝ} (hx : x ∈ Set.uIcc a b) (hy : y ∈ Set.uIcc a b) :
    |x - y| ≤ |a - b| := by
  rw [Set.uIcc, Set.mem_Icc] at hx hy
  rw [abs_le]
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab, max_eq_right hab] at hx hy
    rw [abs_of_nonpos (sub_nonpos.2 hab)]
    constructor <;> linarith
  · rw [min_eq_right hab, max_eq_left hab] at hx hy
    rw [abs_of_nonneg (sub_nonneg.2 hab)]
    constructor <;> linarith

lemma abs_normMsg_le_of_mem_sandI {d : ℕ} (hd : 2 ≤ d) {Cs : ℝ}
    (hCs : ∀ h : ℕ, 1 ≤ h → |(SCAng.fwd d)^[h] 0 - (SCAng.fwd d)^[h - 1] 0| ≤ Cs / Real.sqrt h)
    {R : ℕ} (hR : 1 ≤ R) {p : ℝ} (hp : p ∈ SCAng.sandI d R) :
    |normMsg d p| ≤ (Cs / (1 - (d : ℝ)⁻¹)) / Real.sqrt R := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hqpos : 0 < 1 - (d : ℝ)⁻¹ := by
    have : (d : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by positivity) hd'
    linarith
  have hfix : (d : ℝ)⁻¹ ∈ SCAng.sandI d R := by simpa [one_div] using SCAng.sand_fixed hd hR
  have hsub : |(d : ℝ)⁻¹ - p| ≤ Cs / Real.sqrt R :=
    (abs_sub_le_of_mem_uIcc hfix hp).trans (hCs R hR)
  unfold normMsg
  rw [abs_div, abs_of_pos hqpos, div_le_iff₀ hqpos]
  calc |(d : ℝ)⁻¹ - p| ≤ Cs / Real.sqrt R := hsub
    _ = Cs / (1 - (d : ℝ)⁻¹) / Real.sqrt R * (1 - (d : ℝ)⁻¹) := by
        rw [div_right_comm, div_mul_cancel₀ _ hqpos.ne']

lemma one_add_normMsg {d : ℕ} (hd : 2 ≤ d) (p : ℝ) :
    1 + normMsg d p = (1 - p) / qd d := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hq : 1 - (d : ℝ)⁻¹ = qd d := by unfold qd; field_simp
  have hq0 : qd d ≠ 0 := (qd_pos hd).ne'
  unfold normMsg
  rw [hq]
  field_simp [hq0]
  unfold qd
  field_simp [hd0]
  ring

lemma one_add_normMsg_nonneg {d : ℕ} (hd : 2 ≤ d) {h : ℕ} {p : ℝ} (hp : p ∈ SCAng.sandI d h) :
    0 ≤ 1 + normMsg d p := by
  rw [one_add_normMsg hd]
  exact div_nonneg (by linarith [(sandI_mem_unit hd hp).2]) (qd_pos hd).le

lemma fwdV_mem_sandI {d : ℕ} (hd : 2 ≤ d) {R : ℕ} (hR : 1 ≤ R) {p : Fin d → ℝ}
    (hp : ∀ i, p i ∈ SCAng.sandI d R) :
    SCAng.fwdV (lamc d) p ∈ SCAng.sandI d R := by
  have hmem := SCAng.fwdV_mem_uIcc hd (SCAng.iter_mem hd R) (SCAng.iter_mem hd (R - 1)) hp
  rw [SCAng.iter_succ' R, SCAng.iter_succ' (R - 1), Nat.sub_add_cancel hR] at hmem
  exact SCAng.sand_nested hd hR hmem

lemma normMsg_fwdV {d : ℕ} (hd : 2 ≤ d) (p : Fin d → ℝ) (hp : ∀ i, p i ≤ 1) :
    (1 - ∏ i, (1 + normMsg d (p i))) / ((d : ℝ) - 1 + ∏ i, (1 + normMsg d (p i))) =
      normMsg d (SCAng.fwdV (lamc d) p) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
  have hqpos : 0 < qd d := qd_pos hd
  have hq0 : qd d ≠ 0 := hqpos.ne'
  have hlpos : 0 < lamc d := lamc_pos hd
  have hkey : lamc d * qd d ^ d = 1 / ((d : ℝ) - 1) := lamc_mul_qd_pow hd
  set P : ℝ := ∏ i : Fin d, (1 - p i) with hPdef
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun i _ => by linarith [hp i]
  have hprod : ∏ i : Fin d, (1 + normMsg d (p i)) = ((d : ℝ) - 1) * (lamc d * P) := by
    have h1 : ∏ i : Fin d, (1 + normMsg d (p i)) = P / qd d ^ d := by
      simp_rw [one_add_normMsg hd]
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [h1, div_eq_iff (pow_ne_zero d hq0)]
    calc P = ((d : ℝ) - 1) * (1 / ((d : ℝ) - 1)) * P := by field_simp [hd1]
      _ = ((d : ℝ) - 1) * (lamc d * qd d ^ d) * P := by rw [hkey]
      _ = ((d : ℝ) - 1) * (lamc d * P) * qd d ^ d := by ring
  set X : ℝ := lamc d * P
  have hX0 : 0 ≤ X := mul_nonneg hlpos.le hP0
  have h1X : (1 + X) ≠ 0 := by linarith
  have hden : ((d : ℝ) - 1) + ((d : ℝ) - 1) * X ≠ 0 := by nlinarith
  have h1d : 1 - (d : ℝ)⁻¹ ≠ 0 := by
    have : (1 : ℝ) - (d : ℝ)⁻¹ = ((d : ℝ) - 1) / d := by field_simp [hd0]
    rw [this]; exact div_ne_zero hd1 hd0
  rw [hprod]
  unfold normMsg SCAng.fwdV
  change (1 - ((d : ℝ) - 1) * X) / ((d : ℝ) - 1 + ((d : ℝ) - 1) * X) =
    ((d : ℝ)⁻¹ - X / (1 + X)) / (1 - (d : ℝ)⁻¹)
  field_simp [hd0, hd1, h1X, hden, h1d]
  ring

lemma finset_step_mem_sandI {V : Type} [DecidableEq V] {d R : ℕ} (hd : 2 ≤ d) (hR : 1 ≤ R)
    {S : Finset V} (hcard : S.card = d) {p : V → ℝ} (hp : ∀ w ∈ S, p w ∈ SCAng.sandI d R) :
    ∃ q ∈ SCAng.sandI d R,
      (1 - prodOne S (fun w => normMsg d (p w))) /
          ((d : ℝ) - 1 + prodOne S (fun w => normMsg d (p w))) =
        normMsg d q := by
  let e : Fin d ≃ {w // w ∈ S} := (S.equivFinOfCardEq hcard).symm
  let pf : Fin d → ℝ := fun i => p (e i).1
  have hpf : ∀ i, pf i ∈ SCAng.sandI d R := fun i => hp (e i).1 (e i).2
  have hprod : prodOne S (fun w => normMsg d (p w)) = ∏ i : Fin d, (1 + normMsg d (pf i)) := by
    unfold prodOne
    rw [← Finset.prod_coe_sort S (fun w => 1 + normMsg d (p w))]
    exact (Equiv.prod_comp e (fun w : {w // w ∈ S} => 1 + normMsg d (p w.1))).symm
  refine ⟨SCAng.fwdV (lamc d) pf, fwdV_mem_sandI hd hR hpf, ?_⟩
  rw [hprod]
  exact normMsg_fwdV hd pf fun i => (sandI_mem_unit hd (hpf i)).2

section sandGraph

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Subpath `[prd t₀, vtx t₀, …, vtx (t₀ + j)]` extracted from `u`. -/
def routeSeg (a₀ : V) (u : List V) (t₀ j : ℕ) : List V :=
  if t₀ = 0 then a₀ :: u.take (j + 1) else (u.drop (t₀ - 1)).take (j + 2)

lemma routeSeg_length {a₀ : V} {u : List V} {M t₀ j : ℕ} (hlen : u.length = M + 1)
    (h : t₀ + j ≤ M) : (routeSeg a₀ u t₀ j).length = j + 2 := by
  unfold routeSeg
  split_ifs with ht0
  · simp [Nat.min_eq_left (by omega : j + 1 ≤ u.length)]
  · simp [Nat.min_eq_left (by omega : j + 2 ≤ u.length - (t₀ - 1))]

lemma getLastD_eq_getElem_of_length {α : Type*} {q : List α} {n : ℕ} (dflt : α)
    (h : q.length = n + 1) : q.getLastD dflt = q[n]'(by omega) := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
  have h1 : q.length - 1 = n := by omega
  rw [h1, List.getElem?_eq_getElem (by omega)]; rfl

lemma routeSeg_getElem {a₀ x : V} {u : List V} {M t₀ j : ℕ} (hlen : u.length = M + 1)
    (h : t₀ + j ≤ M) {i : ℕ} (hi : i < (routeSeg a₀ u t₀ j).length) :
    (routeSeg a₀ u t₀ j)[i] = if i = 0 then prd a₀ u t₀ else vtx x u (t₀ + i - 1) := by
  have hi' : i < j + 2 := by rwa [routeSeg_length hlen h] at hi
  by_cases ht0 : t₀ = 0
  · subst ht0
    by_cases hi0 : i = 0
    · subst hi0; simp [routeSeg, prd]
    · cases i with
      | zero => contradiction
      | succ i' =>
        simp only [routeSeg, ↓reduceIte, List.getElem_cons_succ, List.getElem_take,
          Nat.succ_ne_zero]
        rw [vtx_eq_getElem (by omega)]; simp
  · by_cases hi0 : i = 0
    · subst hi0
      simp only [routeSeg, if_neg ht0, List.getElem_take, List.getElem_drop, add_zero, ↓reduceIte]
      rw [prd_eq_getElem (by omega) (by omega)]
    · simp only [routeSeg, if_neg ht0, if_neg hi0, List.getElem_take, List.getElem_drop]
      rw [vtx_eq_getElem (by omega)]
      congr 1; omega

lemma routeSeg_mem_fwdPaths {a₀ x : V} (hadj : G.Adj a₀ x) {M : ℕ} {u : List V}
    (hu : u ∈ rtPre G a₀ x M) {t₀ j : ℕ} (h : t₀ + j ≤ M) :
    routeSeg a₀ u t₀ j ∈ SCLarge.fwdPaths G (prd a₀ u t₀) (vtx x u t₀) j := by
  obtain ⟨hh, hnd, hch, hlen, ha0⟩ := rtPre_props G hu
  have hqlen : (routeSeg a₀ u t₀ j).length = j + 2 := routeSeg_length hlen h
  unfold SCLarge.fwdPaths
  rw [Finset.mem_filter, Walks.mem_pfrom]
  refine ⟨⟨?_, ?_, ?_⟩, hqlen, ?_⟩
  · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega : 0 < (routeSeg a₀ u t₀ j).length)]
    congr 1
    simpa using routeSeg_getElem (a₀ := a₀) (x := x) hlen h (i := 0) (by omega)
  · unfold routeSeg
    split_ifs with ht0
    · rw [List.nodup_cons]
      exact ⟨fun hm => ha0 (List.mem_of_mem_take hm), hnd.take⟩
    · exact hnd.drop.take
  · rw [List.isChain_iff_getElem]
    intro i hi
    have h1 := routeSeg_getElem (a₀ := a₀) (x := x) hlen h (i := i) (by omega)
    have h2 := routeSeg_getElem (a₀ := a₀) (x := x) hlen h (i := i + 1) hi
    rw [h1, h2]
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    by_cases hi0 : i = 0
    · subst hi0; simpa using rtPre_adj_prd_vtx G hadj hu (t := t₀) (by omega)
    · rw [if_neg hi0]
      have hsub : t₀ + (i + 1) - 1 = t₀ + i := by omega
      rw [hsub, vtx_eq_getElem (by omega), vtx_eq_getElem (by omega)]
      have hidx : t₀ + i - 1 + 1 = t₀ + i := by omega
      have := List.isChain_iff_getElem.1 hch (t₀ + i - 1) (by omega)
      simpa [hidx] using this
  · rw [List.getElem?_eq_getElem (by omega : 1 < (routeSeg a₀ u t₀ j).length)]
    congr 1
    simpa using routeSeg_getElem (a₀ := a₀) (x := x) hlen h (i := 1) (by omega)

lemma routeSeg_getLastD {a₀ x : V} {u : List V} {M t₀ j : ℕ} (hlen : u.length = M + 1)
    (h : t₀ + j ≤ M) (dflt : V) :
    (routeSeg a₀ u t₀ j).getLastD dflt = vtx x u (t₀ + j) := by
  have hqlen := routeSeg_length (a₀ := a₀) hlen h
  rw [getLastD_eq_getElem_of_length dflt hqlen]
  simpa using routeSeg_getElem (x := x) hlen h (i := j + 1) (by omega)

lemma routeSeg_prev {a₀ x : V} {u : List V} {M t₀ j : ℕ} (hlen : u.length = M + 1)
    (h : t₀ + j ≤ M) (dflt : V) :
    (routeSeg a₀ u t₀ j).getD j dflt = prd a₀ u (t₀ + j) := by
  have hqlen := routeSeg_length (a₀ := a₀) hlen h
  rw [List.getD_eq_getElem _ _ (by omega : j < (routeSeg a₀ u t₀ j).length)]
  rw [routeSeg_getElem (x := x) hlen h (i := j) (by omega)]
  split_ifs with hj0
  · subst hj0; simp
  · rw [vtx_eq_getElem (by omega), prd_eq_getElem (by omega) (by omega)]

lemma prd_mem_inc {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {a₀ x : V} (hadj : G.Adj a₀ x)
    {t₁ k' : ℕ} (hk' : k' < nBat R θ) (hstart : (batAt R θ k').start ≤ t₁)
    {u : List V} (hu : u ∈ rtPre G a₀ x t₁) :
    prd a₀ u (batAt R θ k').start ∈ insert a₀ (retInt G R θ a₀ x u k') := by
  have hc := batches_contig hc0 hR hθ
  cases k' with
  | zero =>
    have h0 : (batAt R θ 0).start = 0 := by
      rw [batAt_eq_getElem R θ hk']; exact hc.head_start hk'
    rw [h0]; simp [prd]
  | succ k'' =>
    apply Finset.mem_insert_of_mem
    unfold retInt
    rw [Finset.mem_biUnion]
    refine ⟨k'', Finset.mem_range.2 (Nat.lt_succ_self _), Finset.mem_sdiff.2 ?_⟩
    have hk''n : k'' < nBat R θ := by omega
    have hbnd := batAt_bounds hc0 hR hθ hk''n
    have hstep : (batAt R θ k'').start + (batAt R θ k'').len = (batAt R θ (k'' + 1)).start := by
      rw [batAt_eq_getElem R θ hk''n, batAt_eq_getElem R θ hk']
      exact hc.step k'' hk'
    obtain ⟨_, _, _, hlen, _⟩ := rtPre_props G hu
    constructor
    · unfold fwdSet
      rw [Finset.mem_biUnion]
      refine ⟨(batAt R θ k'').len - 1, Finset.mem_range.2 (by omega), Finset.mem_image.2 ?_⟩
      refine ⟨routeSeg a₀ u (batAt R θ k'').start ((batAt R θ k'').len - 1),
        routeSeg_mem_fwdPaths G hadj hu (by omega), ?_⟩
      rw [routeSeg_getLastD (x := x) hlen (by omega), vtx_eq_getElem (by omega),
        prd_eq_getElem (by omega) (by omega)]
      congr 1; omega
    · rw [hstep]
      intro hmem
      unfold fwdSet at hmem
      rw [Finset.mem_biUnion] at hmem
      obtain ⟨j, _, hjmem⟩ := hmem
      rw [Finset.mem_image] at hjmem
      obtain ⟨q, hq, hqlast⟩ := hjmem
      unfold SCLarge.fwdPaths at hq
      rw [Finset.mem_filter, Walks.mem_pfrom] at hq
      obtain ⟨⟨hqhead, hqnd, _⟩, hqlen, _⟩ := hq
      have hq0 : q[0]'(by omega) = prd a₀ u (batAt R θ (k'' + 1)).start := by
        have := List.head?_eq_getElem? (l := q)
        rw [hqhead, List.getElem?_eq_getElem (by omega : 0 < q.length)] at this
        exact Option.some.inj this.symm
      have hql : q[j + 1]'(by omega) = prd a₀ u (batAt R θ (k'' + 1)).start := by
        rw [getLastD_eq_getElem_of_length _ hqlen] at hqlast
        exact hqlast
      have hinj := (List.nodup_iff_injective_getElem.1 hqnd) (a₁ := ⟨j + 1, by omega⟩)
        (a₂ := ⟨0, by omega⟩) (hql.trans hq0.symm)
      simp at hinj

lemma fwdPath_extend {d D r : ℕ} {O Inc : Finset V} {p₀ v₀ z : V}
    (hchk : chkFwd G d O Inc p₀ v₀ D) (hp0 : p₀ ∈ Inc)
    {q : List V} (hq : q ∈ SCLarge.fwdPaths G p₀ v₀ r) (hr : r < D)
    (hz : z ∈ (G.neighborFinset (q.getLastD p₀)).erase (q.getD r p₀)) :
    q ++ [z] ∈ SCLarge.fwdPaths G p₀ v₀ (r + 1) := by
  have hq' := hq
  unfold SCLarge.fwdPaths at hq'
  rw [Finset.mem_filter, Walks.mem_pfrom] at hq'
  obtain ⟨⟨hqhead, hqnd, hqch⟩, hqlen, hq1⟩ := hq'
  set y := q.getLastD p₀ with hydef
  have hy_eq : q[r + 1]'(by omega) = y := (getLastD_eq_getElem_of_length p₀ hqlen).symm
  have hprev_eq : q.getD r p₀ = q[r]'(by omega) := List.getD_eq_getElem q p₀ (by omega)
  rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset, hprev_eq] at hz
  obtain ⟨hzne, hadj_yz⟩ := hz
  have hz_not_mem : z ∉ q := by
    intro hzm
    rw [List.mem_iff_getElem] at hzm
    obtain ⟨i, hi, hqi⟩ := hzm
    by_cases hi_last : i = r + 1
    · subst hi_last; rw [hy_eq] at hqi; exact G.ne_of_adj hadj_yz hqi
    · by_cases hi_prev : i = r
      · subst hi_prev; exact hzne hqi.symm
      · by_cases hi0 : i = 0
        · subst hi0
          have hq0 : q[0]'(by omega) = p₀ := by
            have := List.head?_eq_getElem? (l := q)
            rw [hqhead, List.getElem?_eq_getElem (by omega : 0 < q.length)] at this
            exact Option.some.inj this.symm
          have hr1 : 1 ≤ r := by omega
          have hno := (hchk.2.2 r hr1 (by omega) q hq).2.2 p₀ hp0
          have hzp0 : z = p₀ := hqi.symm.trans hq0
          exact hno (by rw [← hydef, ← hzp0]; exact hadj_yz)
        · let q2 : List V := q.take (i + 1) ++ [y]
          have hq2_len : q2.length = i + 2 := by
            simp [q2, Nat.min_eq_left (by omega : i + 1 ≤ q.length)]
          have hy_notin : y ∉ q.take (i + 1) := by
            intro hym
            rw [List.mem_iff_getElem] at hym
            obtain ⟨m, hm, hqm⟩ := hym
            rw [List.length_take] at hm
            rw [List.getElem_take] at hqm
            have hinj := (List.nodup_iff_injective_getElem.1 hqnd)
              (a₁ := ⟨m, by omega⟩) (a₂ := ⟨r + 1, by omega⟩) (hqm.trans hy_eq.symm)
            simp at hinj; omega
          have hq2_mem : q2 ∈ SCLarge.fwdPaths G p₀ v₀ i := by
            unfold SCLarge.fwdPaths
            rw [Finset.mem_filter, Walks.mem_pfrom]
            refine ⟨⟨?_, ?_, ?_⟩, hq2_len, ?_⟩
            · simp only [q2]
              have hne : q.take (i + 1) ≠ [] := by
                intro hnil
                have hlen0 := congrArg List.length hnil
                rw [List.length_take, Nat.min_eq_left (by omega : i + 1 ≤ q.length),
                  List.length_nil] at hlen0
                omega
              rw [List.head?_append_of_ne_nil _ hne, List.head?_take, if_neg (by omega)]
              exact hqhead
            · simp only [q2]
              rw [List.nodup_append]
              exact ⟨hqnd.take, List.nodup_singleton y, fun a ha b hb => by
                rw [List.mem_singleton.1 hb]; rintro rfl; exact hy_notin ha⟩
            · simp only [q2]
              rw [List.isChain_append]
              refine ⟨hqch.take (i + 1), List.isChain_singleton y, fun a ha b hb => ?_⟩
              rw [List.head?_singleton, Option.mem_some_iff] at hb
              rw [List.getLast?_eq_getElem?, List.length_take,
                Nat.min_eq_left (by omega : i + 1 ≤ q.length),
                show i + 1 - 1 = i by omega,
                List.getElem?_eq_getElem (by rw [List.length_take]; omega),
                List.getElem_take, Option.mem_some_iff] at ha
              rw [← ha, ← hb, hqi]; exact hadj_yz.symm
            · simp only [q2]
              rw [List.getElem?_append_left (by rw [List.length_take]; omega),
                List.getElem?_take_of_lt (by omega)]
              exact hq1
          have heq := hchk.2.1 i (by omega) r (by omega) q2 hq2_mem q hq (by simp [q2, hydef])
          have hlen_eq : q2.length = q.length := congrArg List.length heq
          omega
  unfold SCLarge.fwdPaths
  rw [Finset.mem_filter, Walks.mem_pfrom]
  refine ⟨⟨?_, ?_, ?_⟩, by simp [hqlen], ?_⟩
  · rw [List.head?_append_of_ne_nil _ (by intro h; simp [h] at hqlen)]; exact hqhead
  · rw [List.nodup_append]
    exact ⟨hqnd, List.nodup_singleton z, fun a ha b hb => by
      rw [List.mem_singleton.1 hb]; rintro rfl; exact hz_not_mem ha⟩
  · rw [List.isChain_append]
    refine ⟨hqch, List.isChain_singleton z, fun a ha b hb => ?_⟩
    rw [List.head?_singleton, Option.mem_some_iff] at hb
    rw [List.getLast?_eq_getElem?, hqlen, show r + 2 - 1 = r + 1 by omega,
      List.getElem?_eq_getElem (by omega), hy_eq, Option.mem_some_iff] at ha
    rw [← ha, ← hb]; exact hadj_yz
  · rw [List.getElem?_append_left (by omega)]; exact hq1

lemma fwdPath_kids_card {d D r : ℕ} {O Inc : Finset V} {p₀ v₀ : V}
    (hchk : chkFwd G d O Inc p₀ v₀ D) {q : List V} (hq : q ∈ SCLarge.fwdPaths G p₀ v₀ r)
    (hr : r < D) :
    ((G.neighborFinset (q.getLastD p₀)).erase (q.getD r p₀)).card = d := by
  have hdeg : G.degree (q.getLastD p₀) = d + 1 := hchk.1 r hr q hq
  unfold SCLarge.fwdPaths at hq
  rw [Finset.mem_filter, Walks.mem_pfrom] at hq
  obtain ⟨⟨_, _, hqch⟩, hqlen, _⟩ := hq
  have hy_eq : q[r + 1]'(by omega) = q.getLastD p₀ :=
    (getLastD_eq_getElem_of_length p₀ hqlen).symm
  have hprev_eq : q.getD r p₀ = q[r]'(by omega) := List.getD_eq_getElem q p₀ (by omega)
  have hadj : G.Adj (q.getLastD p₀) (q.getD r p₀) := by
    rw [← hy_eq, hprev_eq]
    exact (List.isChain_iff_getElem.1 hqch r (by omega)).symm
  rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G _ _).2 hadj),
    SimpleGraph.card_neighborFinset_eq_degree, hdeg]
  omega

def stepFwdPath (d : ℕ) (p₀ : V) (q : List V) (i : Fin d) : List V :=
  let N := (G.neighborFinset (q.getLastD p₀)).erase (q.getD (q.length - 2) p₀)
  if hc : N.card = d then q ++ [((N.equivFinOfCardEq hc).symm i).1] else q

lemma fwdOcc_mem_sandI {d D r₀ h : ℕ} (hd : 2 ≤ d) (hh : 1 ≤ h) (hrh : r₀ + h ≤ D)
    {O Inc : Finset V} {p₀ v₀ : V} (hchk : chkFwd G d O Inc p₀ v₀ D) (hp0 : p₀ ∈ Inc)
    {q₀ : List V} (hq₀ : q₀ ∈ SCLarge.fwdPaths G p₀ v₀ r₀) (σ : V → Bool) :
    SCLarge.fwdOcc G d σ h (q₀.getD r₀ p₀) (q₀.getLastD p₀) ∈ SCAng.sandI d h := by
  let walkP : List (Fin d) → List V := fun γ => γ.foldl (stepFwdPath G d p₀) q₀
  have hwalk_append : ∀ (γ : List (Fin d)) (i : Fin d),
      walkP (γ ++ [i]) = stepFwdPath G d p₀ (walkP γ) i := fun γ i => by simp [walkP]
  have hwalk_mem : ∀ γ : List (Fin d), γ.length ≤ h →
      walkP γ ∈ SCLarge.fwdPaths G p₀ v₀ (r₀ + γ.length) := by
    intro γ
    induction γ using List.reverseRecOn with
    | nil => intro _; simpa [walkP] using hq₀
    | append_singleton γ i ih =>
      intro hlen
      rw [List.length_append, List.length_singleton] at hlen ⊢
      have hq : walkP γ ∈ SCLarge.fwdPaths G p₀ v₀ (r₀ + γ.length) := ih (by omega)
      have hqlen : (walkP γ).length = r₀ + γ.length + 2 := (Finset.mem_filter.1 hq).2.1
      have hlt : r₀ + γ.length < D := by omega
      have hcard : ((G.neighborFinset ((walkP γ).getLastD p₀)).erase
          ((walkP γ).getD ((walkP γ).length - 2) p₀)).card = d := by
        rw [hqlen, show r₀ + γ.length + 2 - 2 = r₀ + γ.length by omega]
        exact fwdPath_kids_card G hchk hq hlt
      rw [hwalk_append]
      unfold stepFwdPath
      rw [dif_pos hcard]
      set z := (((G.neighborFinset ((walkP γ).getLastD p₀)).erase
        ((walkP γ).getD ((walkP γ).length - 2) p₀)).equivFinOfCardEq hcard).symm i
      have hz : z.1 ∈ (G.neighborFinset ((walkP γ).getLastD p₀)).erase
          ((walkP γ).getD (r₀ + γ.length) p₀) := by
        have hidx : (walkP γ).length - 2 = r₀ + γ.length := by omega
        simpa only [hidx] using z.2
      simpa [add_assoc] using fwdPath_extend G hchk hp0 hq hlt hz
  let occTree : List (Fin d) → ℝ := fun γ =>
    SCLarge.fwdOcc G d σ (h - γ.length)
      ((walkP γ).getD ((walkP γ).length - 2) p₀) ((walkP γ).getLastD p₀)
  have htree : SCAng.IsCritOccTree d h occTree := by
    refine ⟨?_, ?_, ?_⟩
    · intro γ hγ
      have hq := hwalk_mem γ (by omega)
      have hqlen : (walkP γ).length = r₀ + γ.length + 2 := (Finset.mem_filter.1 hq).2.1
      have hlt : r₀ + γ.length < D := by omega
      set N := (G.neighborFinset ((walkP γ).getLastD p₀)).erase
        ((walkP γ).getD ((walkP γ).length - 2) p₀) with hNdef
      have hcard : N.card = d := by
        rw [hNdef, hqlen, show r₀ + γ.length + 2 - 2 = r₀ + γ.length by omega]
        exact fwdPath_kids_card G hchk hq hlt
      have hsub : h - γ.length = (h - (γ.length + 1)) + 1 := by omega
      have hchild : ∀ i : Fin d,
          occTree (γ ++ [i]) =
            SCLarge.fwdOcc G d σ (h - (γ.length + 1)) ((walkP γ).getLastD p₀)
              ((N.equivFinOfCardEq hcard).symm i).1 := by
        intro i
        dsimp only [occTree]
        rw [List.length_append, List.length_singleton, hwalk_append]
        unfold stepFwdPath
        rw [dif_pos hcard]
        set z := ((N.equivFinOfCardEq hcard).symm i).1
        have hlast : (walkP γ ++ [z]).getLastD p₀ = z := by simp
        have hprev : (walkP γ ++ [z]).getD ((walkP γ ++ [z]).length - 2) p₀ =
            (walkP γ).getLastD p₀ := by
          rw [List.length_append, List.length_singleton,
            show (walkP γ).length + 1 - 2 = (walkP γ).length - 1 by omega,
            List.getD_eq_getElem _ _ (by rw [List.length_append, List.length_singleton]; omega),
            List.getElem_append_left (by omega),
            List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
            List.getElem?_eq_getElem (by omega)]
          rfl
        rw [hlast, hprev]
      dsimp only [occTree]
      rw [hsub, SCLarge.fwdOcc, SCAng.fwdV]
      have hprod : ∏ w ∈ N, (1 - SCLarge.fwdOcc G d σ (h - (γ.length + 1))
            ((walkP γ).getLastD p₀) w) =
          ∏ i : Fin d, (1 - occTree (γ ++ [i])) := by
        simp_rw [hchild]
        rw [← Finset.prod_coe_sort N
          (fun w => 1 - SCLarge.fwdOcc G d σ (h - (γ.length + 1)) ((walkP γ).getLastD p₀) w)]
        exact (Equiv.prod_comp (N.equivFinOfCardEq hcard).symm
          (fun w : {w // w ∈ N} =>
            1 - SCLarge.fwdOcc G d σ (h - (γ.length + 1)) ((walkP γ).getLastD p₀) w.1)).symm
      rw [← hNdef, hprod]
    · intro γ hγ; dsimp only [occTree]; rw [hγ, Nat.sub_self, SCLarge.fwdOcc]
      unfold SCPositive.spinR; split_ifs <;> norm_num
    · intro γ hγ; dsimp only [occTree]; rw [hγ, Nat.sub_self, SCLarge.fwdOcc]
      unfold SCPositive.spinR; split_ifs <;> norm_num
  have hroot := SCAng.sand_mem hd hh htree
  have hq0len : q₀.length = r₀ + 2 := (Finset.mem_filter.1 hq₀).2.1
  simpa [occTree, walkP, hq0len] using hroot

lemma T0Ref_bounds {d : ℕ} (hd : 2 ≤ d) {Cs : ℝ} (hCs0 : 0 ≤ Cs)
    (hCs : ∀ h : ℕ, 1 ≤ h → |(SCAng.fwd d)^[h] 0 - (SCAng.fwd d)^[h - 1] 0| ≤ Cs / Real.sqrt h)
    {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R) {θ : RPar K (nbMax c0)}
    (hθ : θ ∈ parSet c0 K R) {W : V → ℝ} {O : Finset V} {a₀ x : V} (hadj : G.Adj a₀ x)
    {t₁ : ℕ} (ht₁ : t₁ ≤ totLen θ) {u : List V} (hu : u ∈ rtPre G a₀ x t₁)
    (hchk : ∀ k < nBat R θ, (batAt R θ k).start < t₁ → chkAt G d c0 W O R θ a₀ x u k)
    (σ : V → Bool) {s : ℕ} (hs : s < t₁) :
    0 ≤ T0Ref d G R θ a₀ x u s σ ∧
      T0Ref d G R θ a₀ x u s σ ≤ Real.exp ((d : ℝ) * (Cs / (1 - (d : ℝ)⁻¹)) / Real.sqrt R) := by
  have hc := batches_contig hc0 hR hθ
  obtain ⟨_, _, _, hulen, _⟩ := rtPre_props G hu
  set C7 : ℝ := Cs / (1 - (d : ℝ)⁻¹) with hC7def
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hqpos : 0 < 1 - (d : ℝ)⁻¹ := by
    have : (d : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by positivity) hd'
    linarith
  have hC7nn : 0 ≤ C7 := div_nonneg hCs0 hqpos.le
  -- Step 1: at every step `t < t₁`, `kidsF` has card `d`, contains `vtx (t+1)`,
  -- and every `gRef` comes from an occupancy in `sandI d R`.
  have hstep_info : ∀ t < t₁,
      (kidsF G (prd a₀ u t) (vtx x u t)).card = d ∧
      vtx x u (t + 1) ∈ kidsF G (prd a₀ u t) (vtx x u t) ∧
      ∀ w ∈ kidsF G (prd a₀ u t) (vtx x u t),
        ∃ p ∈ SCAng.sandI d R, gRef d G R θ x u t w σ = normMsg d p := by
    intro t ht
    obtain ⟨k', hk', hst, hend⟩ := hc.exists_covering (Nat.zero_le t) (by omega)
    have hk'n : k' < nBat R θ := hk'
    have hst' : (batAt R θ k').start ≤ t := by rw [batAt_eq_getElem R θ hk'n]; exact hst
    have hend' : t < (batAt R θ k').start + (batAt R θ k').len := by
      rw [batAt_eq_getElem R θ hk'n]; exact hend
    have hbof : batOf R θ t = k' := batOf_eq hc0 hR hθ hk'n hst' hend'
    have hchk_k' : chkFwd G d O (insert a₀ (retInt G R θ a₀ x u k'))
        (prd a₀ u (batAt R θ k').start) (vtx x u (batAt R θ k').start) (3 * R) :=
      (hchk k' hk'n (by omega)).2.2
    have hp0 : prd a₀ u (batAt R θ k').start ∈ insert a₀ (retInt G R θ a₀ x u k') :=
      prd_mem_inc G hc0 hR hθ hadj hk'n (by omega) hu
    have hbnd := batAt_bounds hc0 hR hθ hk'n
    set t₀ := (batAt R θ k').start
    set j := t - t₀
    have hj_add : t₀ + j = t := by omega
    have hjlt : j < 3 * R := by omega
    have hqt : routeSeg a₀ u t₀ j ∈ SCLarge.fwdPaths G (prd a₀ u t₀) (vtx x u t₀) j :=
      routeSeg_mem_fwdPaths G hadj hu (by omega)
    have hqt_last : (routeSeg a₀ u t₀ j).getLastD (prd a₀ u t₀) = vtx x u t := by
      rw [routeSeg_getLastD (x := x) hulen (by omega), hj_add]
    have hqt_prev : (routeSeg a₀ u t₀ j).getD j (prd a₀ u t₀) = prd a₀ u t := by
      rw [routeSeg_prev (x := x) hulen (by omega), hj_add]
    have hcard : (kidsF G (prd a₀ u t) (vtx x u t)).card = d := by
      unfold kidsF; rw [← hqt_last, ← hqt_prev]
      exact fwdPath_kids_card G hchk_k' hqt hjlt
    refine ⟨hcard, rtPre_next_mem_kidsF G hu ht, fun w hw => ?_⟩
    set dep := (batAt R θ k').dep - j - 1
    have hdep_ge : R ≤ dep := by omega
    have hdep_pos : 1 ≤ dep := by omega
    have hsum_le : (j + 1) + dep ≤ 3 * R := by omega
    have hw' : w ∈ (G.neighborFinset ((routeSeg a₀ u t₀ j).getLastD (prd a₀ u t₀))).erase
        ((routeSeg a₀ u t₀ j).getD j (prd a₀ u t₀)) := by rwa [hqt_last, hqt_prev]
    have hqw := fwdPath_extend G hchk_k' hp0 hqt hjlt hw'
    have hocc_mem := fwdOcc_mem_sandI G hd hdep_pos hsum_le hchk_k' hp0 hqw σ
    have hqw_last : (routeSeg a₀ u t₀ j ++ [w]).getLastD (prd a₀ u t₀) = w := by simp
    have hqw_prev : (routeSeg a₀ u t₀ j ++ [w]).getD (j + 1) (prd a₀ u t₀) = vtx x u t := by
      have hlen_qt := routeSeg_length (a₀ := a₀) hulen (t₀ := t₀) (j := j) (by omega)
      rw [List.getD_eq_getElem _ _ (by simp [hlen_qt]),
        List.getElem_append_left (by omega),
        ← getLastD_eq_getElem_of_length (prd a₀ u t₀) hlen_qt, hqt_last]
    rw [hqw_last, hqw_prev] at hocc_mem
    refine ⟨SCLarge.fwdOcc G d σ dep (vtx x u t) w,
      sandI_antitone' hd hR hdep_ge hocc_mem, ?_⟩
    unfold gRef normMsg; rw [hbof]
  -- Step 2: by induction on `t ≤ t₁`, `aRef … t = normMsg d pa` with `pa ∈ sandI d R`.
  have ha_mem : ∀ t ≤ t₁, ∃ pa ∈ SCAng.sandI d R, aRef d G R θ a₀ x u σ t = normMsg d pa := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨(d : ℝ)⁻¹, by simpa [one_div] using SCAng.sand_fixed hd hR, ?_⟩
      simp [aRef, normMsg]
    | succ t ih =>
      intro ht
      obtain ⟨pa, hpa, ha_eq⟩ := ih (by omega)
      obtain ⟨hcard, hvmem, hg⟩ := hstep_info t (by omega)
      set S := kidsF G (prd a₀ u t) (vtx x u t)
      set v := vtx x u (t + 1)
      let p : V → ℝ := fun w => if hw : w ∈ S then (hg w hw).choose else (d : ℝ)⁻¹
      have hp_mem : ∀ w ∈ S, p w ∈ SCAng.sandI d R := fun w hw => by
        dsimp only [p]; rw [dif_pos hw]; exact (hg w hw).choose_spec.1
      have hp_eq : ∀ w ∈ S, gRef d G R θ x u t w σ = normMsg d (p w) := fun w hw => by
        dsimp only [p]; rw [dif_pos hw]; exact (hg w hw).choose_spec.2
      let p' : V → ℝ := Function.update p v pa
      have hp'_mem : ∀ w ∈ S, p' w ∈ SCAng.sandI d R := fun w hw => by
        by_cases hwv : w = v
        · subst hwv; simp [p', hpa]
        · simp [p', Function.update_of_ne hwv, hp_mem w hw]
      obtain ⟨q, hq, hq_eq⟩ := finset_step_mem_sandI hd hR hcard hp'_mem
      have hprod_eq : (1 + aRef d G R θ a₀ x u σ t) *
            prodOne (S.erase v) (fun w => gRef d G R θ x u t w σ) =
          prodOne S (fun w => normMsg d (p' w)) := by
        unfold prodOne
        rw [← Finset.mul_prod_erase S (fun w => 1 + normMsg d (p' w)) hvmem]
        congr 1
        · simp [p', ha_eq]
        · refine Finset.prod_congr rfl fun w hw => ?_
          have hne : w ≠ v := (Finset.mem_erase.1 hw).1
          have hwS : w ∈ S := (Finset.mem_erase.1 hw).2
          simp [p', Function.update_of_ne hne, hp_eq w hwS]
      refine ⟨q, hq, ?_⟩
      change (1 - (1 + aRef d G R θ a₀ x u σ t) *
            prodOne (S.erase v) (fun w => gRef d G R θ x u t w σ)) /
          ((d : ℝ) - 1 + (1 + aRef d G R θ a₀ x u σ t) *
            prodOne (S.erase v) (fun w => gRef d G R θ x u t w σ)) = normMsg d q
      rw [hprod_eq]; exact hq_eq
  -- Step 3: bound `T0Ref` at step `s < t₁`
  obtain ⟨hcard_s, hvmem_s, hg_s⟩ := hstep_info s hs
  obtain ⟨pa, hpa, ha_eq⟩ := ha_mem s (by omega)
  set S := kidsF G (prd a₀ u s) (vtx x u s)
  set v := vtx x u (s + 1)
  have h1a_nn : 0 ≤ 1 + aRef d G R θ a₀ x u σ s := by
    rw [ha_eq]; exact one_add_normMsg_nonneg hd hpa
  have h1a_le : 1 + aRef d G R θ a₀ x u σ s ≤ 1 + C7 / Real.sqrt R := by
    have habs : |aRef d G R θ a₀ x u σ s| ≤ C7 / Real.sqrt R := by
      rw [ha_eq]; exact abs_normMsg_le_of_mem_sandI hd hCs hR hpa
    linarith [(abs_le.1 habs).2]
  have hfac : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ S.erase v,
      0 ≤ 1 + t * gRef d G R θ x u s w σ ∧
        1 + t * gRef d G R θ x u s w σ ≤ 1 + C7 / Real.sqrt R := by
    intro t ht w hw
    obtain ⟨pw, hpw, hpeq⟩ := hg_s w (Finset.mem_of_mem_erase hw)
    have hnn := one_add_normMsg_nonneg hd hpw
    have habs := abs_normMsg_le_of_mem_sandI hd hCs hR hpw
    rw [hpeq]
    constructor
    · have : 1 + t * normMsg d pw = (1 - t) * 1 + t * (1 + normMsg d pw) := by ring
      rw [this]
      exact add_nonneg (mul_nonneg (by linarith [ht.2]) zero_le_one) (mul_nonneg ht.1 hnn)
    · have h1 : normMsg d pw ≤ C7 / Real.sqrt R := (abs_le.1 habs).2
      have h2 : t * normMsg d pw ≤ C7 / Real.sqrt R := by
        calc t * normMsg d pw ≤ t * (C7 / Real.sqrt R) := mul_le_mul_of_nonneg_left h1 ht.1
          _ ≤ 1 * (C7 / Real.sqrt R) := mul_le_mul_of_nonneg_right ht.2 (by positivity)
          _ = C7 / Real.sqrt R := one_mul _
      linarith
  have hprod_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ ∏ w ∈ S.erase v, (1 + t * gRef d G R θ x u s w σ) :=
    fun t ht => Finset.prod_nonneg fun w hw => (hfac t ht w hw).1
  have hcard_er : (S.erase v).card = d - 1 := by
    rw [Finset.card_erase_of_mem hvmem_s, hcard_s]
  have hprod_le : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∏ w ∈ S.erase v, (1 + t * gRef d G R θ x u s w σ) ≤ (1 + C7 / Real.sqrt R) ^ (d - 1) := by
    intro t ht
    calc ∏ w ∈ S.erase v, (1 + t * gRef d G R θ x u s w σ)
        ≤ ∏ _w ∈ S.erase v, (1 + C7 / Real.sqrt R) :=
          Finset.prod_le_prod₀ (fun w hw => (hfac t ht w hw).1) (fun w hw => (hfac t ht w hw).2)
      _ = (1 + C7 / Real.sqrt R) ^ (S.erase v).card := Finset.prod_const _
      _ = (1 + C7 / Real.sqrt R) ^ (d - 1) := by rw [hcard_er]
  have hcont : Continuous (fun t : ℝ => ∏ w ∈ S.erase v, (1 + t * gRef d G R θ x u s w σ)) :=
    continuous_finsetProd _ fun w _ =>
      continuous_const.add (continuous_id.mul continuous_const)
  have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..1, ∏ w ∈ S.erase v, (1 + t * gRef d G R θ x u s w σ) :=
    intervalIntegral.integral_nonneg (by norm_num) hprod_nn
  have hint_le : ∫ t in (0 : ℝ)..1, ∏ w ∈ S.erase v, (1 + t * gRef d G R θ x u s w σ) ≤
      (1 + C7 / Real.sqrt R) ^ (d - 1) := by
    have hmono : ∫ t in (0 : ℝ)..1, ∏ w ∈ S.erase v, (1 + t * gRef d G R θ x u s w σ) ≤
        ∫ _t in (0 : ℝ)..1, (1 + C7 / Real.sqrt R) ^ (d - 1) :=
      intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
        (hcont.intervalIntegrable 0 1) intervalIntegrable_const hprod_le
    simpa using hmono
  unfold T0Ref
  refine ⟨mul_nonneg h1a_nn hint_nn, ?_⟩
  have hpow_d : (1 + C7 / Real.sqrt R) * (1 + C7 / Real.sqrt R) ^ (d - 1) =
      (1 + C7 / Real.sqrt R) ^ d := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d)]
  calc (1 + aRef d G R θ a₀ x u σ s) *
        ∫ t in (0 : ℝ)..1, ∏ w ∈ S.erase v, (1 + t * gRef d G R θ x u s w σ)
      ≤ (1 + C7 / Real.sqrt R) * (1 + C7 / Real.sqrt R) ^ (d - 1) :=
        mul_le_mul h1a_le hint_le hint_nn (by positivity)
    _ = (1 + C7 / Real.sqrt R) ^ d := hpow_d
    _ ≤ (Real.exp (C7 / Real.sqrt R)) ^ d :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (C7 / Real.sqrt R)]) d
    _ = Real.exp ((d : ℝ) * C7 / Real.sqrt R) := by
        rw [← Real.exp_nat_mul]; congr 1; ring

lemma prod_T0Ref_bounds {d : ℕ} (hd : 2 ≤ d) {Cs : ℝ} (hCs0 : 0 ≤ Cs)
    (hCs : ∀ h : ℕ, 1 ≤ h → |(SCAng.fwd d)^[h] 0 - (SCAng.fwd d)^[h - 1] 0| ≤ Cs / Real.sqrt h)
    {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R) {θ : RPar K (nbMax c0)}
    (hθ : θ ∈ parSet c0 K R) {W : V → ℝ} {O : Finset V} {a₀ x : V} (hadj : G.Adj a₀ x)
    {t₀ t₁ : ℕ} (ht₀ : t₀ ≤ t₁) (ht₁ : t₁ ≤ totLen θ) {u : List V} (hu : u ∈ rtPre G a₀ x t₁)
    (hchk : ∀ k < nBat R θ, (batAt R θ k).start < t₁ → chkAt G d c0 W O R θ a₀ x u k)
    (σ : V → Bool) :
    0 ≤ ∏ s ∈ Ico t₀ t₁, T0Ref d G R θ a₀ x u s σ ∧
      ∏ s ∈ Ico t₀ t₁, T0Ref d G R θ a₀ x u s σ ≤
        Real.exp ((Bc c0 K : ℝ) * (d : ℝ) * (Cs / (1 - (d : ℝ)⁻¹)) * Real.sqrt R) := by
  set C7 : ℝ := Cs / (1 - (d : ℝ)⁻¹)
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hqpos : 0 < 1 - (d : ℝ)⁻¹ := by
    have : (d : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by positivity) hd'
    linarith
  have hC7nn : 0 ≤ C7 := div_nonneg hCs0 hqpos.le
  have hstep : ∀ s ∈ Ico t₀ t₁,
      0 ≤ T0Ref d G R θ a₀ x u s σ ∧
        T0Ref d G R θ a₀ x u s σ ≤ Real.exp ((d : ℝ) * C7 / Real.sqrt R) :=
    fun s hs => T0Ref_bounds G hd hCs0 hCs hc0 hR hθ hadj ht₁ hu hchk σ (Finset.mem_Ico.1 hs).2
  refine ⟨Finset.prod_nonneg fun s hs => (hstep s hs).1, ?_⟩
  have hdiff : t₁ - t₀ ≤ Bc c0 K * R := (Nat.sub_le t₁ t₀).trans (ht₁.trans (totLen_le_Bc_mul_R hc0 hθ))
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  have hsqR : 0 < Real.sqrt R := Real.sqrt_pos.2 hRpos
  calc ∏ s ∈ Ico t₀ t₁, T0Ref d G R θ a₀ x u s σ
      ≤ ∏ _s ∈ Ico t₀ t₁, Real.exp ((d : ℝ) * C7 / Real.sqrt R) :=
        Finset.prod_le_prod₀ (fun s hs => (hstep s hs).1) (fun s hs => (hstep s hs).2)
    _ = (Real.exp ((d : ℝ) * C7 / Real.sqrt R)) ^ (t₁ - t₀) := by rw [Finset.prod_const, Nat.card_Ico]
    _ = Real.exp (((t₁ - t₀ : ℕ) : ℝ) * ((d : ℝ) * C7 / Real.sqrt R)) := by rw [← Real.exp_nat_mul]
    _ ≤ Real.exp (((Bc c0 K * R : ℕ) : ℝ) * ((d : ℝ) * C7 / Real.sqrt R)) := by
        apply Real.exp_le_exp.2
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdiff) (by positivity)
    _ = Real.exp ((Bc c0 K : ℝ) * (d : ℝ) * C7 * Real.sqrt R) := by
        congr 1
        push_cast
        have hRmul : (R : ℝ) / Real.sqrt R = Real.sqrt R := by
          rw [div_eq_iff hsqR.ne', Real.mul_self_sqrt hRpos.le]
        calc (Bc c0 K : ℝ) * (R : ℝ) * ((d : ℝ) * C7 / Real.sqrt R)
            = (Bc c0 K : ℝ) * (d : ℝ) * C7 * ((R : ℝ) / Real.sqrt R) := by ring
          _ = (Bc c0 K : ℝ) * (d : ℝ) * C7 * Real.sqrt R := by rw [hRmul]

end sandGraph

/-! ## Section 6: Pointwise bounds on `partP`, `Jm`, `multB` -/

lemma abs_prod_neg {α : Type*} (S : Finset α) (f : α → ℝ) :
    |∏ s ∈ S, f s| = |∏ s ∈ S, (-f s)| := by
  rw [Finset.prod_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

section multBounds

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma abs_partP_le {d : ℕ} (hd : 2 ≤ d) {Cs : ℝ} (hCs0 : 0 ≤ Cs)
    (hCs : ∀ h : ℕ, 1 ≤ h → |(SCAng.fwd d)^[h] 0 - (SCAng.fwd d)^[h - 1] 0| ≤ Cs / Real.sqrt h)
    {lamLo Cb c0 ρ κ C8 : ℝ} {K : ℕ} (hc0 : 0 < c0) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hκ : 0 < κ) (hC8 : 0 ≤ C8)
    {lam : V → ℝ} {O : Finset V} {W : V → ℝ} {a₀ x : V} (hrow : RowOK G d lamLo Cb lam O W a₀ x)
    (hJ8 : ∀ θ ∈ parSet c0 K (Rsc G d c0 W x), ∀ t₀ t₁ : ℕ, t₀ ≤ t₁ → t₁ ≤ totLen θ →
      t₁ - t₀ ≤ Bc c0 K * Rsc G d c0 W x → ∀ u ∈ rtPre G a₀ x t₁,
      (∀ k < nBat (Rsc G d c0 W x) θ, (batAt (Rsc G d c0 W x) θ k).start < t₁ →
        chkAt G d c0 W O (Rsc G d c0 W x) θ a₀ x u k) →
      ∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ →
        |∏ s ∈ Ico t₀ t₁, (-stepF G d lam (Rsc G d c0 W x) θ a₀ x u s σ) -
            ∏ s ∈ Ico t₀ t₁, T0Ref d G (Rsc G d c0 W x) θ a₀ x u s σ| ≤
          C8 * (ρ ^ t₀ + (Rsc G d c0 W x : ℝ) * Real.exp (-(κ * (Rsc G d c0 W x : ℝ)))) *
            ∏ s ∈ Ico t₀ t₁, T0Ref d G (Rsc G d c0 W x) θ a₀ x u s σ)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K (Rsc G d c0 W x))
    {M t₀ t₁ : ℕ} (ht₀ : t₀ ≤ t₁) (ht₁M : t₁ ≤ M) (ht₁ : t₁ ≤ totLen θ)
    {u : List V} (hu : u ∈ rtPre G a₀ x M)
    (hchk : ∀ k < nBat (Rsc G d c0 W x) θ, (batAt (Rsc G d c0 W x) θ k).start < t₁ →
      chkAt G d c0 W O (Rsc G d c0 W x) θ a₀ x u k)
    {σ : V → Bool} (hσ : 0 < SCProb.hcMu G lam σ) :
    |partP G d lam (Rsc G d c0 W x) θ a₀ x u t₀ t₁ σ| ≤
      (1 + C8 * (1 + 1 / κ)) *
        Real.exp ((Bc c0 K : ℝ) * (d : ℝ) * (Cs / (1 - (d : ℝ)⁻¹)) *
          Real.sqrt (Rsc G d c0 W x)) := by
  set R := Rsc G d c0 W x
  have hR : 1 ≤ R := Nat.one_le_pow _ _ (by omega)
  set u₁ := u.take (t₁ + 1)
  have hu₁ : u₁ ∈ rtPre G a₀ x t₁ := rtPre_take G ht₁M hu
  have hpre : u₁ <+: u := List.take_prefix (t₁ + 1) u
  have hu₁len : u₁.length = t₁ + 1 := (rtPre_props G hu₁).2.2.2.1
  have hchk₁ : ∀ k < nBat R θ, (batAt R θ k).start < t₁ → chkAt G d c0 W O R θ a₀ x u₁ k := by
    intro k hk hst
    exact (chkAt_prefix_iff G hc0 hR hθ hpre hk (by omega)).2 (hchk k hk hst)
  have hdiff : t₁ - t₀ ≤ Bc c0 K * R :=
    (Nat.sub_le t₁ t₀).trans (ht₁.trans (totLen_le_Bc_mul_R hc0 hθ))
  have hj8 := hJ8 θ hθ t₀ t₁ ht₀ ht₁ hdiff u₁ hu₁ hchk₁ σ hσ
  obtain ⟨hT0nn, hT0le⟩ := prod_T0Ref_bounds G hd hCs0 hCs hc0 hR hθ hrow.dart ht₀ ht₁ hu₁ hchk₁ σ
  have hpeq : partP G d lam R θ a₀ x u t₀ t₁ σ = partP G d lam R θ a₀ x u₁ t₀ t₁ σ :=
    (partP_prefix_eq G hc0 hR hθ hpre ht₁ (by omega) σ).symm
  rw [hpeq]
  unfold partP
  rw [abs_prod_neg]
  set P := ∏ s ∈ Ico t₀ t₁, (-stepF G d lam R θ a₀ x u₁ s σ)
  set Q := ∏ s ∈ Ico t₀ t₁, T0Ref d G R θ a₀ x u₁ s σ
  have hρle : ρ ^ t₀ ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
  have hRexp : (R : ℝ) * Real.exp (-(κ * (R : ℝ))) ≤ 1 / κ :=
    mul_exp_neg_le hκ (Nat.cast_nonneg R)
  have hPabs : |P| ≤ (1 + C8 * (ρ ^ t₀ + (R : ℝ) * Real.exp (-(κ * (R : ℝ))))) * Q := by
    have htri : |P| - |Q| ≤ |P - Q| := abs_sub_abs_le_abs_sub P Q
    rw [abs_of_nonneg hT0nn] at htri
    linarith
  have hcoef : 1 + C8 * (ρ ^ t₀ + (R : ℝ) * Real.exp (-(κ * (R : ℝ)))) ≤ 1 + C8 * (1 + 1 / κ) := by
    nlinarith
  calc |P| ≤ (1 + C8 * (ρ ^ t₀ + (R : ℝ) * Real.exp (-(κ * (R : ℝ))))) * Q := hPabs
    _ ≤ (1 + C8 * (1 + 1 / κ)) * Q := mul_le_mul_of_nonneg_right hcoef hT0nn
    _ ≤ (1 + C8 * (1 + 1 / κ)) *
        Real.exp ((Bc c0 K : ℝ) * (d : ℝ) * (Cs / (1 - (d : ℝ)⁻¹)) * Real.sqrt R) :=
        mul_le_mul_of_nonneg_left hT0le (by positivity)

lemma abs_Jm_le {d : ℕ} (hd : 2 ≤ d) {Cs : ℝ} (hCs0 : 0 ≤ Cs)
    (hCs : ∀ h : ℕ, 1 ≤ h → |(SCAng.fwd d)^[h] 0 - (SCAng.fwd d)^[h - 1] 0| ≤ Cs / Real.sqrt h)
    {lamLo Cb c0 ρ κ C8 : ℝ} {K : ℕ} (hc0 : 0 < c0) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hκ : 0 < κ) (hC8 : 0 ≤ C8)
    {lam : V → ℝ} {O : Finset V} {W : V → ℝ} {a₀ x : V} (hrow : RowOK G d lamLo Cb lam O W a₀ x)
    (hJ8 : ∀ θ ∈ parSet c0 K (Rsc G d c0 W x), ∀ t₀ t₁ : ℕ, t₀ ≤ t₁ → t₁ ≤ totLen θ →
      t₁ - t₀ ≤ Bc c0 K * Rsc G d c0 W x → ∀ u ∈ rtPre G a₀ x t₁,
      (∀ k < nBat (Rsc G d c0 W x) θ, (batAt (Rsc G d c0 W x) θ k).start < t₁ →
        chkAt G d c0 W O (Rsc G d c0 W x) θ a₀ x u k) →
      ∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ →
        |∏ s ∈ Ico t₀ t₁, (-stepF G d lam (Rsc G d c0 W x) θ a₀ x u s σ) -
            ∏ s ∈ Ico t₀ t₁, T0Ref d G (Rsc G d c0 W x) θ a₀ x u s σ| ≤
          C8 * (ρ ^ t₀ + (Rsc G d c0 W x : ℝ) * Real.exp (-(κ * (Rsc G d c0 W x : ℝ)))) *
            ∏ s ∈ Ico t₀ t₁, T0Ref d G (Rsc G d c0 W x) θ a₀ x u s σ)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K (Rsc G d c0 W x))
    {M h : ℕ} (hh : h ≤ K) (hM : blkStart θ h ≤ M) {u : List V} (hu : u ∈ rtPre G a₀ x M)
    (hchk : ∀ k < nBat (Rsc G d c0 W x) θ, (batAt (Rsc G d c0 W x) θ k).start < blkStart θ h →
      chkAt G d c0 W O (Rsc G d c0 W x) θ a₀ x u k)
    {σ : V → Bool} (hσ : 0 < SCProb.hcMu G lam σ) :
    |Jm G d lam (Rsc G d c0 W x) θ a₀ x u h σ| ≤
      ((2 + C8 * (1 + 1 / κ)) *
        Real.exp ((Bc c0 K : ℝ) * (d : ℝ) * (Cs / (1 - (d : ℝ)⁻¹)) *
          Real.sqrt (Rsc G d c0 W x))) ^ K := by
  set R := Rsc G d c0 W x
  set E := Real.exp ((Bc c0 K : ℝ) * (d : ℝ) * (Cs / (1 - (d : ℝ)⁻¹)) * Real.sqrt R)
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hqpos : 0 < 1 - (d : ℝ)⁻¹ := by
    have : (d : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by positivity) hd'
    linarith
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hbase1 : 1 ≤ (2 + C8 * (1 + 1 / κ)) * E := by
    have h2 : (1 : ℝ) ≤ 2 + C8 * (1 + 1 / κ) := by
      have : 0 ≤ C8 * (1 + 1 / κ) := by positivity
      linarith
    nlinarith
  unfold Jm
  rw [Finset.abs_prod]
  have hfac : ∀ h' ∈ range h, |blkW G d lam R θ a₀ x u h' σ - 1| ≤
      (2 + C8 * (1 + 1 / κ)) * E := by
    intro h' hh'
    have hh'lt : h' < h := mem_range.1 hh'
    have hle1 : blkStart θ h' ≤ blkStart θ (h' + 1) := blkStart_mono θ (by omega)
    have hle2 : blkStart θ (h' + 1) ≤ blkStart θ h := blkStart_mono θ (by omega)
    have hle3 : blkStart θ (h' + 1) ≤ totLen θ := blkStart_le_totLen θ (by omega)
    have hp := abs_partP_le G hd hCs0 hCs hc0 hρ0 hρ1 hκ hC8 hrow hJ8 hθ hle1 (hle2.trans hM)
      hle3 hu (fun k hk hst => hchk k hk (lt_of_lt_of_le hst hle2)) hσ
    unfold blkW
    calc |partP G d lam R θ a₀ x u (blkStart θ h') (blkStart θ (h' + 1)) σ - 1|
        ≤ |partP G d lam R θ a₀ x u (blkStart θ h') (blkStart θ (h' + 1)) σ| + 1 := by
          simpa using abs_sub _ (1 : ℝ)
      _ ≤ (1 + C8 * (1 + 1 / κ)) * E + 1 := by linarith
      _ ≤ (1 + C8 * (1 + 1 / κ)) * E + 1 * E := by linarith
      _ = (2 + C8 * (1 + 1 / κ)) * E := by ring
  calc ∏ h' ∈ range h, |blkW G d lam R θ a₀ x u h' σ - 1|
      ≤ ∏ _h' ∈ range h, ((2 + C8 * (1 + 1 / κ)) * E) :=
        Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) hfac
    _ = ((2 + C8 * (1 + 1 / κ)) * E) ^ h := by rw [Finset.prod_const, Finset.card_range]
    _ ≤ ((2 + C8 * (1 + 1 / κ)) * E) ^ K := pow_le_pow_right₀ hbase1 hh

lemma abs_multB_le {d : ℕ} (hd : 2 ≤ d) {Cs : ℝ} (hCs0 : 0 ≤ Cs)
    (hCs : ∀ h : ℕ, 1 ≤ h → |(SCAng.fwd d)^[h] 0 - (SCAng.fwd d)^[h - 1] 0| ≤ Cs / Real.sqrt h)
    {lamLo Cb c0 ρ κ C8 : ℝ} {K : ℕ} (hc0 : 0 < c0) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hκ : 0 < κ) (hC8 : 0 ≤ C8)
    {lam : V → ℝ} {O : Finset V} {W : V → ℝ} {a₀ x : V} (hrow : RowOK G d lamLo Cb lam O W a₀ x)
    (hJ8 : ∀ θ ∈ parSet c0 K (Rsc G d c0 W x), ∀ t₀ t₁ : ℕ, t₀ ≤ t₁ → t₁ ≤ totLen θ →
      t₁ - t₀ ≤ Bc c0 K * Rsc G d c0 W x → ∀ u ∈ rtPre G a₀ x t₁,
      (∀ k < nBat (Rsc G d c0 W x) θ, (batAt (Rsc G d c0 W x) θ k).start < t₁ →
        chkAt G d c0 W O (Rsc G d c0 W x) θ a₀ x u k) →
      ∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ →
        |∏ s ∈ Ico t₀ t₁, (-stepF G d lam (Rsc G d c0 W x) θ a₀ x u s σ) -
            ∏ s ∈ Ico t₀ t₁, T0Ref d G (Rsc G d c0 W x) θ a₀ x u s σ| ≤
          C8 * (ρ ^ t₀ + (Rsc G d c0 W x : ℝ) * Real.exp (-(κ * (Rsc G d c0 W x : ℝ)))) *
            ∏ s ∈ Ico t₀ t₁, T0Ref d G (Rsc G d c0 W x) θ a₀ x u s σ)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K (Rsc G d c0 W x))
    {k : ℕ} (hk : k < nBat (Rsc G d c0 W x) θ)
    {u : List V} (hu : u ∈ rtPre G a₀ x (batAt (Rsc G d c0 W x) θ k).start)
    (hok : okBef G d c0 W O (Rsc G d c0 W x) θ a₀ x u k)
    {σ : V → Bool} (hσ : 0 < SCProb.hcMu G lam σ) :
    |multB G d lam (Rsc G d c0 W x) θ a₀ x u k σ| ≤
      ((2 + C8 * (1 + 1 / κ)) *
        Real.exp ((Bc c0 K : ℝ) * (d : ℝ) * (Cs / (1 - (d : ℝ)⁻¹)) *
          Real.sqrt (Rsc G d c0 W x))) ^ (K + 1) := by
  set R := Rsc G d c0 W x
  have hR : 1 ≤ R := Nat.one_le_pow _ _ (by omega)
  have hc := batches_contig hc0 hR hθ
  have hbnd := batAt_bounds hc0 hR hθ hk
  have hst_le : (batAt R θ k).start ≤ totLen θ := by
    have h1 := hc.add_len_le_end k hk
    rw [batAt_eq_getElem R θ hk]; omega
  have hchk_lt : ∀ k' < nBat R θ, (batAt R θ k').start < (batAt R θ k).start →
      chkAt G d c0 W O R θ a₀ x u k' := by
    intro k' hk' hlt
    have hk'lt : k' < k := by
      rw [batAt_eq_getElem R θ hk', batAt_eq_getElem R θ hk] at hlt
      exact hc.lt_of_start_lt hk' hk hlt
    exact hok k' hk'lt
  set E := Real.exp ((Bc c0 K : ℝ) * (d : ℝ) * (Cs / (1 - (d : ℝ)⁻¹)) * Real.sqrt R)
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hJm := abs_Jm_le G hd hCs0 hCs hc0 hρ0 hρ1 hκ hC8 hrow hJ8 hθ (by omega) hbnd.2.2.2.2.2 hu
    (fun k' hk' hlt => hchk_lt k' hk' (lt_of_lt_of_le hlt hbnd.2.2.2.2.2)) hσ
  have hP := abs_partP_le G hd hCs0 hCs hc0 hρ0 hρ1 hκ hC8 hrow hJ8 hθ hbnd.2.2.2.2.2 le_rfl
    hst_le hu hchk_lt hσ
  have hP' : |partP G d lam R θ a₀ x u (blkStart θ (batAt R θ k).blk) (batAt R θ k).start σ| ≤
      (2 + C8 * (1 + 1 / κ)) * E := by
    calc _ ≤ (1 + C8 * (1 + 1 / κ)) * E := hP
      _ ≤ (2 + C8 * (1 + 1 / κ)) * E := mul_le_mul_of_nonneg_right (by linarith) hE0
  unfold multB
  rw [abs_mul, pow_succ]
  exact mul_le_mul hJm hP' (abs_nonneg _) (by positivity)

end multBounds

/-! ## Section 7: `termFail` and `termRes` bounds -/

lemma abs_termFail_le {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) {Cs : ℝ} (hCs0 : 0 ≤ Cs)
    (hCs : ∀ h : ℕ, 1 ≤ h → |(SCAng.fwd d)^[h] 0 - (SCAng.fwd d)^[h - 1] 0| ≤ Cs / Real.sqrt h)
    {lamLo Cb c0 ρ κ C8 : ℝ} {K : ℕ} (hlo : 0 < lamLo) (hc0 : 0 < c0) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hκ : 0 < κ) (hC8 : 0 ≤ C8)
    {lam : V → ℝ} {O : Finset V} {W : V → ℝ} {a₀ x : V} (hrow : RowOK G d lamLo Cb lam O W a₀ x)
    (hJ8 : ∀ θ ∈ parSet c0 K (Rsc G d c0 W x), ∀ t₀ t₁ : ℕ, t₀ ≤ t₁ → t₁ ≤ totLen θ →
      t₁ - t₀ ≤ Bc c0 K * Rsc G d c0 W x → ∀ u ∈ rtPre G a₀ x t₁,
      (∀ k < nBat (Rsc G d c0 W x) θ, (batAt (Rsc G d c0 W x) θ k).start < t₁ →
        chkAt G d c0 W O (Rsc G d c0 W x) θ a₀ x u k) →
      ∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ →
        |∏ s ∈ Ico t₀ t₁, (-stepF G d lam (Rsc G d c0 W x) θ a₀ x u s σ) -
            ∏ s ∈ Ico t₀ t₁, T0Ref d G (Rsc G d c0 W x) θ a₀ x u s σ| ≤
          C8 * (ρ ^ t₀ + (Rsc G d c0 W x : ℝ) * Real.exp (-(κ * (Rsc G d c0 W x : ℝ)))) *
            ∏ s ∈ Ico t₀ t₁, T0Ref d G (Rsc G d c0 W x) θ a₀ x u s σ)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K (Rsc G d c0 W x))
    {σ : V → Bool} (hσ : 0 < SCProb.hcMu G lam σ) :
    |termFail G d lam c0 W O (Rsc G d c0 W x) θ a₀ x σ| ≤
      ((2 + C8 * (1 + 1 / κ)) *
        Real.exp ((Bc c0 K : ℝ) * (d : ℝ) * (Cs / (1 - (d : ℝ)⁻¹)) *
          Real.sqrt (Rsc G d c0 W x))) ^ (K + 1) *
        failMass G d c0 W O (Rsc G d c0 W x) θ a₀ x := by
  set R := Rsc G d c0 W x
  set E := Real.exp ((Bc c0 K : ℝ) * (d : ℝ) * (Cs / (1 - (d : ℝ)⁻¹)) * Real.sqrt R)
  set M := ((2 + C8 * (1 + 1 / κ)) * E) ^ (K + 1)
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hqpos : 0 < 1 - (d : ℝ)⁻¹ := by
    have : (d : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by positivity) hd'
    linarith
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hbase1 : 1 ≤ (2 + C8 * (1 + 1 / κ)) * E := by
    have : 0 ≤ C8 * (1 + 1 / κ) := by positivity
    nlinarith
  have hMnn : 0 ≤ M := by positivity
  have hlam : ∀ v, 0 ≤ lam v := fun v => by
    rcases hrow.lam_ok v with h | h
    · rw [h]
    · exact hlo.le.trans h.1
  unfold termFail failMass
  rw [mul_add]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    have hk' : k < nBat R θ := mem_range.1 hk
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u hu => ?_)
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((d : ℝ)⁻¹) ^ (batAt R θ k).start)]
    by_cases hcond : okBef G d c0 W O R θ a₀ x u k ∧ ¬ chkAt G d c0 W O R θ a₀ x u k
    · rw [if_pos hcond, if_pos hcond, mul_one, abs_mul]
      have hmb := abs_multB_le G hd hCs0 hCs hc0 hρ0 hρ1 hκ hC8 hrow hJ8 hθ hk' hu hcond.1 hσ
      have hY := abs_Yrow_le_one G hlam (rtPre_adj_prd_vtx G hrow.dart hu le_rfl) σ
      have hprod : |multB G d lam R θ a₀ x u k σ| *
          |SCCutsPre.Yrow (SCProb.hcMu G lam) (prd a₀ u (batAt R θ k).start)
            (vtx x u (batAt R θ k).start) σ| ≤ M := by
        calc _ ≤ M * 1 := mul_le_mul hmb hY (abs_nonneg _) hMnn
          _ = M := mul_one _
      calc ((d : ℝ)⁻¹) ^ (batAt R θ k).start *
            (|multB G d lam R θ a₀ x u k σ| *
              |SCCutsPre.Yrow (SCProb.hcMu G lam) (prd a₀ u (batAt R θ k).start)
                (vtx x u (batAt R θ k).start) σ|)
          ≤ ((d : ℝ)⁻¹) ^ (batAt R θ k).start * M :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = M * ((d : ℝ)⁻¹) ^ (batAt R θ k).start := mul_comm _ _
    · rw [if_neg hcond, if_neg hcond]; simp
  · rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u hu => ?_)
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((d : ℝ)⁻¹) ^ (totLen θ))]
    by_cases hcond : okBef G d c0 W O R θ a₀ x u (nBat R θ) ∧ ¬ chkFin G d c0 W O R θ a₀ x u
    · rw [if_pos hcond, if_pos hcond, mul_one, abs_mul]
      have hJm := abs_Jm_le G hd hCs0 hCs hc0 hρ0 hρ1 hκ hC8 hrow hJ8 hθ le_rfl le_rfl hu
        (fun k hk _ => hcond.1 k hk) hσ
      have hJm' : |Jm G d lam R θ a₀ x u K σ| ≤ M :=
        hJm.trans (pow_le_pow_right₀ hbase1 (Nat.le_succ K))
      have hY := abs_Yrow_le_one G hlam (rtPre_adj_prd_vtx G hrow.dart hu le_rfl) σ
      have hprod : |Jm G d lam R θ a₀ x u K σ| *
          |SCCutsPre.Yrow (SCProb.hcMu G lam) (prd a₀ u (totLen θ)) (vtx x u (totLen θ)) σ| ≤ M := by
        calc _ ≤ M * 1 := mul_le_mul hJm' hY (abs_nonneg _) hMnn
          _ = M := mul_one _
      calc ((d : ℝ)⁻¹) ^ (totLen θ) *
            (|Jm G d lam R θ a₀ x u K σ| *
              |SCCutsPre.Yrow (SCProb.hcMu G lam) (prd a₀ u (totLen θ)) (vtx x u (totLen θ)) σ|)
          ≤ ((d : ℝ)⁻¹) ^ (totLen θ) * M := mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = M * ((d : ℝ)⁻¹) ^ (totLen θ) := mul_comm _ _
    · rw [if_neg hcond, if_neg hcond]; simp

lemma abs_termRes_le {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {Cs : ℝ} (hCs0 : 0 ≤ Cs)
    (hCs : ∀ h : ℕ, 1 ≤ h → |(SCAng.fwd d)^[h] 0 - (SCAng.fwd d)^[h - 1] 0| ≤ Cs / Real.sqrt h)
    {lamLo Cb c0 ρ κ C8 C4 ν' CP4 : ℝ} {K : ℕ} (hlo : 0 < lamLo) (hc0 : 0 < c0)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hκ : 0 < κ) (hC8 : 0 ≤ C8) (hC4 : 0 ≤ C4)
    (hν'0 : 0 < ν') (hν'1 : ν' < 1) (hCP4 : 0 ≤ CP4)
    {lam : V → ℝ} {O : Finset V} {W : V → ℝ} {a₀ x : V} (hrow : RowOK G d lamLo Cb lam O W a₀ x)
    (heStep : ∀ a z : V, G.Adj a z → |eStep G lam a z| ≤ C4 * cycleSum G d z ^ ν')
    (hP4G : ∀ (j : ℕ) (z : V),
      ∑ y, Walks.greenLen G d j z y * SCCutsPre.Vc G d W y ≤
        CP4 * (1 + (j : ℝ)) ^ 5 * SCCutsPre.Vc G d W z)
    (hJ8 : ∀ θ ∈ parSet c0 K (Rsc G d c0 W x), ∀ t₀ t₁ : ℕ, t₀ ≤ t₁ → t₁ ≤ totLen θ →
      t₁ - t₀ ≤ Bc c0 K * Rsc G d c0 W x → ∀ u ∈ rtPre G a₀ x t₁,
      (∀ k < nBat (Rsc G d c0 W x) θ, (batAt (Rsc G d c0 W x) θ k).start < t₁ →
        chkAt G d c0 W O (Rsc G d c0 W x) θ a₀ x u k) →
      ∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ →
        |∏ s ∈ Ico t₀ t₁, (-stepF G d lam (Rsc G d c0 W x) θ a₀ x u s σ) -
            ∏ s ∈ Ico t₀ t₁, T0Ref d G (Rsc G d c0 W x) θ a₀ x u s σ| ≤
          C8 * (ρ ^ t₀ + (Rsc G d c0 W x : ℝ) * Real.exp (-(κ * (Rsc G d c0 W x : ℝ)))) *
            ∏ s ∈ Ico t₀ t₁, T0Ref d G (Rsc G d c0 W x) θ a₀ x u s σ)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K (Rsc G d c0 W x))
    {σ : V → Bool} (hσ : 0 < SCProb.hcMu G lam σ) :
    |termRes G d lam c0 W O (Rsc G d c0 W x) θ a₀ x σ| ≤
      C4 * ((2 + C8 * (1 + 1 / κ)) *
        Real.exp ((Bc c0 K : ℝ) * (d : ℝ) * (Cs / (1 - (d : ℝ)⁻¹)) *
          Real.sqrt (Rsc G d c0 W x))) ^ (K + 2) *
      (CP4 ^ ν' * (Bc c0 K : ℝ) * (1 + (Bc c0 K : ℝ)) ^ 5 * (Rsc G d c0 W x : ℝ) ^ 6) *
      SCCutsPre.Vc G d W x ^ ν' := by
  set R := Rsc G d c0 W x
  have hR : 1 ≤ R := Nat.one_le_pow _ _ (by omega)
  have hc := batches_contig hc0 hR hθ
  set E := Real.exp ((Bc c0 K : ℝ) * (d : ℝ) * (Cs / (1 - (d : ℝ)⁻¹)) * Real.sqrt R)
  set M := C4 * ((2 + C8 * (1 + 1 / κ)) * E) ^ (K + 2)
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hMnn : 0 ≤ M := by positivity
  have hlam : ∀ v, 0 ≤ lam v := fun v => by
    rcases hrow.lam_ok v with h | h
    · rw [h]
    · exact hlo.le.trans h.1
  have hVnn : ∀ z, 0 ≤ SCCutsPre.Vc G d W z :=
    fun z => (Vc_pos_le_one G hd hdeg hrow.W_nn z).1.le
  -- Step 1: bound the inside of `termRes` by `M * ∑ k, ∑ j, ∑ u, ∑ u'', d^{-(start+j)} V(vtx)^ν'`
  have hstep1 : |termRes G d lam c0 W O R θ a₀ x σ| ≤
      M * ∑ k ∈ range (nBat R θ), ∑ j ∈ range (batAt R θ k).len,
        ∑ u ∈ rtPre G a₀ x (batAt R θ k).start,
          ∑ u'' ∈ extSet G a₀ x u j,
            ((d : ℝ)⁻¹) ^ ((batAt R θ k).start + j) *
              SCCutsPre.Vc G d W (vtx x u'' ((batAt R θ k).start + j)) ^ ν' := by
    unfold termRes
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    have hk' : k < nBat R θ := mem_range.1 hk
    -- swap the `u` and `j` sums on the RHS
    have hswap : M * ∑ j ∈ range (batAt R θ k).len,
          ∑ u ∈ rtPre G a₀ x (batAt R θ k).start,
            ∑ u'' ∈ extSet G a₀ x u j,
              ((d : ℝ)⁻¹) ^ ((batAt R θ k).start + j) *
                SCCutsPre.Vc G d W (vtx x u'' ((batAt R θ k).start + j)) ^ ν' =
        ∑ u ∈ rtPre G a₀ x (batAt R θ k).start,
          ((d : ℝ)⁻¹) ^ (batAt R θ k).start *
            (M * ∑ j ∈ range (batAt R θ k).len, ∑ u'' ∈ extSet G a₀ x u j,
              ((d : ℝ)⁻¹) ^ j *
                SCCutsPre.Vc G d W (vtx x u'' ((batAt R θ k).start + j)) ^ ν') := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u'' _ => ?_
      rw [pow_add]; ring
    rw [hswap]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u hu => ?_)
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((d : ℝ)⁻¹) ^ (batAt R θ k).start)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    by_cases hlive : liveAt G d c0 W O R θ a₀ x u k
    · rw [if_pos hlive, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      have hjlt : j < (batAt R θ k).len := mem_range.1 hj
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u'' hu'' => ?_)
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((d : ℝ)⁻¹) ^ j)]
      have hulen : u.length = (batAt R θ k).start + 1 := (rtPre_props G hu).2.2.2.1
      have hu''_mem : u'' ∈ rtPre G a₀ x ((batAt R θ k).start + j) := by
        have hm := (Finset.mem_filter.1 hu'').1
        simpa [hulen] using hm
      have hpre : u <+: u'' := (Finset.mem_filter.1 hu'').2
      -- Bound `multB`
      have hmb := abs_multB_le G hd hCs0 hCs hc0 hρ0 hρ1 hκ hC8 hrow hJ8 hθ hk' hu
        (fun k' hk'lt => hlive k' hk'lt.le) hσ
      -- Bound `partP` inside batch `k`
      have hst_end : (batAt R θ k).start + j ≤ totLen θ := by
        have h1 := hc.add_len_le_end k hk'
        rw [← batAt_eq_getElem R θ hk'] at h1; omega
      have hchk_u'' : ∀ k' < nBat R θ, (batAt R θ k').start < (batAt R θ k).start + j →
          chkAt G d c0 W O R θ a₀ x u'' k' := by
        intro k' hk'n hlt
        have hk'le : k' ≤ k := by
          have hlt' : (batches R θ)[k'].start < (batches R θ)[k].start + (batches R θ)[k].len := by
            rw [← batAt_eq_getElem R θ hk'n, ← batAt_eq_getElem R θ hk']; omega
          exact hc.le_of_start_lt_add_len hk'n hk' hlt'
        have hst_le : (batAt R θ k').start < u.length := by
          have hm : (batches R θ)[k'].start ≤ (batches R θ)[k].start := hc.mono_start hk'n hk' hk'le
          rw [← batAt_eq_getElem R θ hk'n, ← batAt_eq_getElem R θ hk'] at hm
          omega
        exact (chkAt_prefix_iff G hc0 hR hθ hpre hk'n hst_le).1 (hlive k' hk'le)
      have hpP := abs_partP_le G hd hCs0 hCs hc0 hρ0 hρ1 hκ hC8 hrow hJ8 hθ (Nat.le_add_right _ _)
        le_rfl hst_end hu''_mem hchk_u'' hσ
      have hpP' : |partP G d lam R θ a₀ x u'' (batAt R θ k).start ((batAt R θ k).start + j) σ| ≤
          (2 + C8 * (1 + 1 / κ)) * E :=
        hpP.trans (mul_le_mul_of_nonneg_right (by linarith) hE0)
      -- Bound `eStep` and `piB`
      have hadj'' := rtPre_adj_prd_vtx G hrow.dart hu''_mem le_rfl
      have heS : |eStep G lam (prd a₀ u'' ((batAt R θ k).start + j))
            (vtx x u'' ((batAt R θ k).start + j))| ≤
          C4 * SCCutsPre.Vc G d W (vtx x u'' ((batAt R θ k).start + j)) ^ ν' :=
        (heStep _ _ hadj'').trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (SCPos0.cycleSum_nonneg G d _)
            (cycleSum_le_Vc G hd hdeg hrow.W_nn _) hν'0.le) hC4)
      have hpi := abs_piB_res_le_one G hlam (bInt G R θ a₀ x u k)
        (prd a₀ u'' ((batAt R θ k).start + j)) (vtx x u'' ((batAt R θ k).start + j)) σ
      have hprod_le : |multB G d lam R θ a₀ x u k σ *
            partP G d lam R θ a₀ x u'' (batAt R θ k).start ((batAt R θ k).start + j) σ *
            eStep G lam (prd a₀ u'' ((batAt R θ k).start + j))
              (vtx x u'' ((batAt R θ k).start + j)) *
            piB (SCProb.hcMu G lam) (bInt G R θ a₀ x u k)
              (fun τ => 1 - SCCutsPre.occB (prd a₀ u'' ((batAt R θ k).start + j)) τ -
                SCCutsPre.occB (vtx x u'' ((batAt R θ k).start + j)) τ) σ| ≤
          M * SCCutsPre.Vc G d W (vtx x u'' ((batAt R θ k).start + j)) ^ ν' := by
        rw [abs_mul, abs_mul, abs_mul]
        have h12 : |multB G d lam R θ a₀ x u k σ| *
              |partP G d lam R θ a₀ x u'' (batAt R θ k).start ((batAt R θ k).start + j) σ| ≤
            ((2 + C8 * (1 + 1 / κ)) * E) ^ (K + 2) := by
          rw [show K + 2 = (K + 1) + 1 by omega, pow_succ]
          exact mul_le_mul hmb hpP' (abs_nonneg _) (by positivity)
        have h123 : |multB G d lam R θ a₀ x u k σ| *
              |partP G d lam R θ a₀ x u'' (batAt R θ k).start ((batAt R θ k).start + j) σ| *
              |eStep G lam (prd a₀ u'' ((batAt R θ k).start + j))
                (vtx x u'' ((batAt R θ k).start + j))| ≤
            M * SCCutsPre.Vc G d W (vtx x u'' ((batAt R θ k).start + j)) ^ ν' := by
          have h123' := mul_le_mul h12 heS (abs_nonneg _) (by positivity)
          simpa [M, mul_assoc, mul_left_comm, mul_comm] using h123'
        calc _ ≤ (M * SCCutsPre.Vc G d W (vtx x u'' ((batAt R θ k).start + j)) ^ ν') * 1 :=
              mul_le_mul h123 hpi (abs_nonneg _) (mul_nonneg hMnn (Real.rpow_nonneg (hVnn _) _))
          _ = M * SCCutsPre.Vc G d W (vtx x u'' ((batAt R θ k).start + j)) ^ ν' := mul_one _
      calc ((d : ℝ)⁻¹) ^ j * _
          ≤ ((d : ℝ)⁻¹) ^ j * (M * SCCutsPre.Vc G d W (vtx x u'' ((batAt R θ k).start + j)) ^ ν') :=
            mul_le_mul_of_nonneg_left hprod_le (by positivity)
        _ = M * (((d : ℝ)⁻¹) ^ j * SCCutsPre.Vc G d W (vtx x u'' ((batAt R θ k).start + j)) ^ ν') := by
            ring
    · rw [if_neg hlive, abs_zero]
      exact mul_nonneg hMnn (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun u'' _ =>
        mul_nonneg (by positivity) (Real.rpow_nonneg (hVnn _) _))
  -- Step 2: collapse `(u, u'')` to `u'' ∈ rtPre ... (start + j)`, then `(k, j)` to `s ∈ range (totLen θ)`
  have hstep2 : ∑ k ∈ range (nBat R θ), ∑ j ∈ range (batAt R θ k).len,
        ∑ u ∈ rtPre G a₀ x (batAt R θ k).start,
          ∑ u'' ∈ extSet G a₀ x u j,
            ((d : ℝ)⁻¹) ^ ((batAt R θ k).start + j) *
              SCCutsPre.Vc G d W (vtx x u'' ((batAt R θ k).start + j)) ^ ν' ≤
      ∑ s ∈ range (totLen θ), ∑ u'' ∈ rtPre G a₀ x s,
        ((d : ℝ)⁻¹) ^ s * SCCutsPre.Vc G d W (vtx x u'' s) ^ ν' := by
    rw [← sum_batches_eq_range hc0 hR hθ
      (fun s => ∑ u'' ∈ rtPre G a₀ x s, ((d : ℝ)⁻¹) ^ s * SCCutsPre.Vc G d W (vtx x u'' s) ^ ν')]
    refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => ?_
    exact sum_rtPre_extSet_le G a₀ x (batAt R θ k).start j
      (fun u'' => mul_nonneg (by positivity) (Real.rpow_nonneg (hVnn _) _))
  -- Step 3: for each `s < totLen θ`, apply Hölder + `sum_rtPre_le_greenLen` + `(P4)`
  have hstep3 : ∀ s ∈ range (totLen θ),
      ∑ u'' ∈ rtPre G a₀ x s, ((d : ℝ)⁻¹) ^ s * SCCutsPre.Vc G d W (vtx x u'' s) ^ ν' ≤
        CP4 ^ ν' * (1 + (Bc c0 K : ℝ)) ^ 5 * (R : ℝ) ^ 5 * SCCutsPre.Vc G d W x ^ ν' := by
    intro s hs
    have hslt : s < totLen θ := mem_range.1 hs
    have hcard : ∑ _u'' ∈ rtPre G a₀ x s, ((d : ℝ)⁻¹) ^ s ≤ 1 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hc' : ((rtPre G a₀ x s).card : ℝ) ≤ (d : ℝ) ^ s := by
        exact_mod_cast rtPre_card_le_pow G hdeg hrow.dart s
      have hdpos : (0 : ℝ) < (d : ℝ) ^ s := by
        have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
        positivity
      rw [inv_pow]
      calc ((rtPre G a₀ x s).card : ℝ) * ((d : ℝ) ^ s)⁻¹
          ≤ (d : ℝ) ^ s * ((d : ℝ) ^ s)⁻¹ := mul_le_mul_of_nonneg_right hc' (inv_nonneg.2 hdpos.le)
        _ = 1 := mul_inv_cancel₀ hdpos.ne'
    have hhold := sum_rpow_le_holder (rtPre G a₀ x s) hν'0 hν'1
      (fun _ _ => by positivity) (fun u'' _ => hVnn (vtx x u'' s)) hcard
    have hgr := sum_rtPre_le_greenLen G d s a₀ x hVnn
    have hp4 := hP4G s x
    have h1s : 1 + (s : ℝ) ≤ (1 + (Bc c0 K : ℝ)) * (R : ℝ) := by
      have hsle : s ≤ Bc c0 K * R := hslt.le.trans (totLen_le_Bc_mul_R hc0 hθ)
      have hsle' : (s : ℝ) ≤ (Bc c0 K : ℝ) * (R : ℝ) := by exact_mod_cast hsle
      have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
      nlinarith
    have h1s_ge1 : (1 : ℝ) ≤ 1 + (s : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) s]
    have hp4_rpow : (CP4 * (1 + (s : ℝ)) ^ 5 * SCCutsPre.Vc G d W x) ^ ν' ≤
        CP4 ^ ν' * (1 + (Bc c0 K : ℝ)) ^ 5 * (R : ℝ) ^ 5 * SCCutsPre.Vc G d W x ^ ν' := by
      rw [Real.mul_rpow (mul_nonneg hCP4 (by positivity)) (hVnn x),
        Real.mul_rpow hCP4 (by positivity)]
      have hpow5 : ((1 + (s : ℝ)) ^ 5) ^ ν' ≤ (1 + (Bc c0 K : ℝ)) ^ 5 * (R : ℝ) ^ 5 := by
        calc ((1 + (s : ℝ)) ^ 5) ^ ν'
            ≤ ((1 + (s : ℝ)) ^ 5) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ h1s_ge1) hν'1.le
          _ = (1 + (s : ℝ)) ^ 5 := Real.rpow_one _
          _ ≤ ((1 + (Bc c0 K : ℝ)) * (R : ℝ)) ^ 5 :=
              pow_le_pow_left₀ (by positivity) h1s 5
          _ = (1 + (Bc c0 K : ℝ)) ^ 5 * (R : ℝ) ^ 5 := mul_pow _ _ 5
      calc CP4 ^ ν' * ((1 + (s : ℝ)) ^ 5) ^ ν' * SCCutsPre.Vc G d W x ^ ν'
          ≤ CP4 ^ ν' * ((1 + (Bc c0 K : ℝ)) ^ 5 * (R : ℝ) ^ 5) * SCCutsPre.Vc G d W x ^ ν' := by
            have hVn : 0 ≤ SCCutsPre.Vc G d W x ^ ν' := Real.rpow_nonneg (hVnn x) _
            gcongr
        _ = CP4 ^ ν' * (1 + (Bc c0 K : ℝ)) ^ 5 * (R : ℝ) ^ 5 * SCCutsPre.Vc G d W x ^ ν' := by ring
    calc ∑ u'' ∈ rtPre G a₀ x s, ((d : ℝ)⁻¹) ^ s * SCCutsPre.Vc G d W (vtx x u'' s) ^ ν'
        ≤ (∑ u'' ∈ rtPre G a₀ x s, ((d : ℝ)⁻¹) ^ s * SCCutsPre.Vc G d W (vtx x u'' s)) ^ ν' := hhold
      _ ≤ (∑ y, Walks.greenLen G d s x y * SCCutsPre.Vc G d W y) ^ ν' :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (hVnn _))
            hgr hν'0.le
      _ ≤ (CP4 * (1 + (s : ℝ)) ^ 5 * SCCutsPre.Vc G d W x) ^ ν' :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun y _ =>
            mul_nonneg (SCPos0.greenLen_nonneg G d s x y) (hVnn y)) hp4 hν'0.le
      _ ≤ CP4 ^ ν' * (1 + (Bc c0 K : ℝ)) ^ 5 * (R : ℝ) ^ 5 * SCCutsPre.Vc G d W x ^ ν' := hp4_rpow
  have hstep4 : ∑ s ∈ range (totLen θ),
        ∑ u'' ∈ rtPre G a₀ x s, ((d : ℝ)⁻¹) ^ s * SCCutsPre.Vc G d W (vtx x u'' s) ^ ν' ≤
      (CP4 ^ ν' * (Bc c0 K : ℝ) * (1 + (Bc c0 K : ℝ)) ^ 5 * (R : ℝ) ^ 6) *
        SCCutsPre.Vc G d W x ^ ν' := by
    have htot : (totLen θ : ℝ) ≤ (Bc c0 K : ℝ) * (R : ℝ) := by
      exact_mod_cast totLen_le_Bc_mul_R hc0 hθ
    calc ∑ s ∈ range (totLen θ), _
        ≤ ∑ _s ∈ range (totLen θ),
            (CP4 ^ ν' * (1 + (Bc c0 K : ℝ)) ^ 5 * (R : ℝ) ^ 5 * SCCutsPre.Vc G d W x ^ ν') :=
          Finset.sum_le_sum hstep3
      _ = (totLen θ : ℝ) *
            (CP4 ^ ν' * (1 + (Bc c0 K : ℝ)) ^ 5 * (R : ℝ) ^ 5 * SCCutsPre.Vc G d W x ^ ν') := by
          simp
      _ ≤ ((Bc c0 K : ℝ) * (R : ℝ)) *
            (CP4 ^ ν' * (1 + (Bc c0 K : ℝ)) ^ 5 * (R : ℝ) ^ 5 * SCCutsPre.Vc G d W x ^ ν') :=
          mul_le_mul_of_nonneg_right htot
            (mul_nonneg (by positivity) (Real.rpow_nonneg (hVnn x) _))
      _ = (CP4 ^ ν' * (Bc c0 K : ℝ) * (1 + (Bc c0 K : ℝ)) ^ 5 * (R : ℝ) ^ 6) *
            SCCutsPre.Vc G d W x ^ ν' := by ring
  calc |termRes G d lam c0 W O R θ a₀ x σ|
      ≤ M * _ := hstep1
    _ ≤ M * ∑ s ∈ range (totLen θ),
          ∑ u'' ∈ rtPre G a₀ x s, ((d : ℝ)⁻¹) ^ s * SCCutsPre.Vc G d W (vtx x u'' s) ^ ν' :=
        mul_le_mul_of_nonneg_left hstep2 hMnn
    _ ≤ M * ((CP4 ^ ν' * (Bc c0 K : ℝ) * (1 + (Bc c0 K : ℝ)) ^ 5 * (R : ℝ) ^ 6) *
          SCCutsPre.Vc G d W x ^ ν') :=
        mul_le_mul_of_nonneg_left hstep4 hMnn
    _ = M * (CP4 ^ ν' * (Bc c0 K : ℝ) * (1 + (Bc c0 K : ℝ)) ^ 5 * (R : ℝ) ^ 6) *
          SCCutsPre.Vc G d W x ^ ν' := by ring

end T41Aux

/-! ## Main theorem [T41] -/

/-- **[T41]** (`proof/batches.md:110-116`, `SCBatchesNodes.lean:70`). -/
theorem t41_proof {d : ℕ} (hd : 2 ≤ d) (hP4 : SCCutsPre.P4Stmt d) (hJ2 : J2Stmt d)
    (hJ4 : J4Stmt d) (hJ8 : J8Stmt d) : T41Stmt d := by
  intro lamLo Cb hlo hCb
  obtain ⟨CP4, _, hCP4, HP4⟩ := hP4
  obtain ⟨c2, hc2, HJ2⟩ := hJ2 lamLo Cb hlo hCb
  obtain ⟨ν, C4, hν, hC4, HJ4⟩ := hJ4
  obtain ⟨c8, hc8, HJ8⟩ := hJ8 lamLo Cb hlo hCb
  obtain ⟨Cs, hCs0, hCs⟩ := SCAng.sand_width hd
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hlogd : 0 < Real.log (d : ℝ) := Real.log_pos (by linarith)
  have hqpos : 0 < 1 - (d : ℝ)⁻¹ := by
    have : (d : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by positivity) hd'
    linarith
  set C7 : ℝ := Cs / (1 - (d : ℝ)⁻¹) with hC7def
  have hC7nn : 0 ≤ C7 := div_nonneg hCs0 hqpos.le
  set ν' : ℝ := min ν (3 / 4) with hν'def
  have hν'gt : (1 : ℝ) / 2 < ν' := lt_min hν (by norm_num)
  have hν'lt : ν' < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hν'0 : 0 < ν' := by linarith
  have hν'le : ν' ≤ ν := min_le_left _ _
  set δ : ℝ := ν' - 1 / 2 with hδdef
  have hδpos : 0 < δ := by linarith
  refine ⟨min c2 c8, lt_min hc2 hc8, fun c0 hc0 hc0s => ?_⟩
  have hc02 : c0 ≤ c2 := hc0s.trans (min_le_left _ _)
  have hc08 : c0 ≤ c8 := hc0s.trans (min_le_right _ _)
  obtain ⟨ρ, κ, hρ0, hρ1, hκ, HJ8K⟩ := HJ8 c0 hc0 hc08
  intro K
  obtain ⟨C2, hC2, HJ2K⟩ := HJ2 c0 hc0 hc02 K
  obtain ⟨C8, hC8, HJ8C⟩ := HJ8K K
  refine ⟨2, fun R0 hR0 => ?_⟩
  -- Explicit constants for the two pieces
  set A : ℝ := (Bc c0 K : ℝ) * (d : ℝ) * C7 with hAdef
  have hAnn : 0 ≤ A := by positivity
  set αF : ℝ := 3 * Real.log (d : ℝ) / (10 * c0) with hαFdef
  have hαF : 0 < αF := by positivity
  set βF : ℝ := ((K + 1 : ℕ) : ℝ) * A with hβFdef
  set CF : ℝ := C2 * (2 + C8 * (1 + 1 / κ)) ^ (K + 1) * Real.exp (βF ^ 2 / (4 * αF)) with hCFdef
  set αR : ℝ := δ * Real.log (d : ℝ) / (2 * c0) with hαRdef
  have hαR : 0 < αR := by positivity
  set βR : ℝ := ((K + 2 : ℕ) : ℝ) * A with hβRdef
  set CR : ℝ := C4 * (2 + C8 * (1 + 1 / κ)) ^ (K + 2) *
      (CP4 ^ ν' * (Bc c0 K : ℝ) * (1 + (Bc c0 K : ℝ)) ^ 5) *
      (720 / αR ^ 6) * Real.exp (βR ^ 2 / (4 * αR)) with hCRdef
  refine ⟨CF + CR, by positivity, ?_⟩
  intro V _ _ G _ hdeg lam O W a₀ x hrow hR0le σ hσ
  set R := Rsc G d c0 W x with hRdef
  have hR2 : 2 ≤ R := hR0.trans hR0le
  have hR1 : 1 ≤ R := by omega
  have hVpos : 0 < SCCutsPre.Vc G d W x := (T41Aux.Vc_pos_le_one G hd hdeg hrow.W_nn x).1
  have hVup : SCCutsPre.Vc G d W x ≤ (d : ℝ) ^ (-(R : ℝ) / c0) :=
    T41Aux.scale_upper_Rsc G hd hdeg hc0 hrow.W_nn x hR2
  have hVup_exp : SCCutsPre.Vc G d W x ≤ Real.exp (-(Real.log (d : ℝ) / c0 * (R : ℝ))) := by
    refine hVup.trans_eq ?_
    rw [Real.rpow_def_of_pos (by linarith : (0 : ℝ) < d)]
    congr 1; ring
  have hJ8G := HJ8C V G hdeg lam O W a₀ x hrow
  -- Split `avgPar (termFail + termRes)`
  have havg_split : avgPar c0 K R (fun θ =>
        termFail G d lam c0 W O R θ a₀ x σ + termRes G d lam c0 W O R θ a₀ x σ) =
      avgPar c0 K R (fun θ => termFail G d lam c0 W O R θ a₀ x σ) +
      avgPar c0 K R (fun θ => termRes G d lam c0 W O R θ a₀ x σ) := by
    unfold avgPar; rw [Finset.sum_add_distrib, mul_add]
  rw [havg_split, add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  -- Part 1: failed checks
  · have hM_fail_eq :
        ((2 + C8 * (1 + 1 / κ)) * Real.exp (A * Real.sqrt R)) ^ (K + 1) =
          (2 + C8 * (1 + 1 / κ)) ^ (K + 1) * Real.exp (βF * Real.sqrt R) := by
      rw [mul_pow, ← Real.exp_nat_mul, hβFdef, ← mul_assoc]
    have hfail_avg : |avgPar c0 K R (fun θ => termFail G d lam c0 W O R θ a₀ x σ)| ≤
        ((2 + C8 * (1 + 1 / κ)) * Real.exp (A * Real.sqrt R)) ^ (K + 1) *
          avgPar c0 K R (fun θ => failMass G d c0 W O R θ a₀ x) := by
      unfold avgPar
      rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)),
        ← mul_assoc, mul_comm _ (((parSet c0 K R).card : ℝ)⁻¹), mul_assoc, Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun θ hθ => ?_)) (inv_nonneg.2 (Nat.cast_nonneg _))
      exact T41Aux.abs_termFail_le G hd hCs0 hCs hlo hc0 hρ0 hρ1 hκ hC8 hrow hJ8G hθ hσ
    have hj2 := HJ2K V G hdeg lam O W a₀ x hrow
    have hV310 : SCCutsPre.Vc G d W x ^ ((4 : ℝ) / 5) ≤
        Real.exp (-(αF * (R : ℝ))) * Real.sqrt (SCCutsPre.Vc G d W x) := by
      rw [Real.sqrt_eq_rpow]
      have hsplit : SCCutsPre.Vc G d W x ^ ((4 : ℝ) / 5) =
          SCCutsPre.Vc G d W x ^ ((3 : ℝ) / 10) * SCCutsPre.Vc G d W x ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_add hVpos]; norm_num
      rw [hsplit]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hVpos.le _)
      calc SCCutsPre.Vc G d W x ^ ((3 : ℝ) / 10)
          ≤ (Real.exp (-(Real.log (d : ℝ) / c0 * (R : ℝ)))) ^ ((3 : ℝ) / 10) :=
            Real.rpow_le_rpow hVpos.le hVup_exp (by norm_num)
        _ = Real.exp (-(Real.log (d : ℝ) / c0 * (R : ℝ)) * ((3 : ℝ) / 10)) :=
            (Real.exp_mul _ _).symm
        _ = Real.exp (-(αF * (R : ℝ))) := by congr 1; rw [hαFdef]; ring
    have hexpF : Real.exp (βF * Real.sqrt R) * Real.exp (-(αF * (R : ℝ))) ≤
        Real.exp (βF ^ 2 / (4 * αF)) := by
      rw [← Real.exp_add, show βF * Real.sqrt R + -(αF * (R : ℝ)) = βF * Real.sqrt R - αF * R by ring]
      exact T41Aux.exp_sqrt_sub_lin_le hαF (Nat.cast_nonneg R)
    calc |avgPar c0 K R (fun θ => termFail G d lam c0 W O R θ a₀ x σ)|
        ≤ ((2 + C8 * (1 + 1 / κ)) * Real.exp (A * Real.sqrt R)) ^ (K + 1) *
            (C2 * SCCutsPre.Vc G d W x ^ ((4 : ℝ) / 5)) :=
          hfail_avg.trans (mul_le_mul_of_nonneg_left hj2 (by positivity))
      _ = C2 * (2 + C8 * (1 + 1 / κ)) ^ (K + 1) * Real.exp (βF * Real.sqrt R) *
            SCCutsPre.Vc G d W x ^ ((4 : ℝ) / 5) := by rw [hM_fail_eq]; ring
      _ ≤ C2 * (2 + C8 * (1 + 1 / κ)) ^ (K + 1) * Real.exp (βF * Real.sqrt R) *
            (Real.exp (-(αF * (R : ℝ))) * Real.sqrt (SCCutsPre.Vc G d W x)) :=
          mul_le_mul_of_nonneg_left hV310 (by positivity)
      _ = C2 * (2 + C8 * (1 + 1 / κ)) ^ (K + 1) *
            (Real.exp (βF * Real.sqrt R) * Real.exp (-(αF * (R : ℝ)))) *
            Real.sqrt (SCCutsPre.Vc G d W x) := by ring
      _ ≤ CF * Real.sqrt (SCCutsPre.Vc G d W x) := by
          rw [hCFdef]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexpF (by positivity)) (Real.sqrt_nonneg _)
  -- Part 2: residuals
  · have hlam01 : ∀ v, 0 ≤ lam v ∧ lam v ≤ lamc d := fun v => by
      rcases hrow.lam_ok v with h | h
      · rw [h]; exact ⟨le_rfl, (lamc_pos hd).le⟩
      · exact ⟨hlo.le.trans h.1, h.2⟩
    have heStep : ∀ a z : V, G.Adj a z → |eStep G lam a z| ≤ C4 * cycleSum G d z ^ ν' := by
      intro a z hadj
      refine (HJ4 V G hdeg lam hlam01 a z hadj).trans (mul_le_mul_of_nonneg_left ?_ hC4)
      have hcs0 := SCPos0.cycleSum_nonneg G d z
      have hcs1 : cycleSum G d z ≤ 1 := by
        linarith [cycleSum_le_three_quarters d hd G hdeg z]
      rcases hcs0.eq_or_lt with h0 | hpos
      · rw [← h0, Real.zero_rpow (by linarith : ν ≠ 0), Real.zero_rpow hν'0.ne']
      · exact Real.rpow_le_rpow_of_exponent_ge hpos hcs1 hν'le
    have hP4G : ∀ (j : ℕ) (z : V),
        ∑ y, Walks.greenLen G d j z y * SCCutsPre.Vc G d W y ≤
          CP4 * (1 + (j : ℝ)) ^ 5 * SCCutsPre.Vc G d W z :=
      (HP4 V G hdeg).2.1 W hrow.W_nn
    have hM_res_eq :
        ((2 + C8 * (1 + 1 / κ)) * Real.exp (A * Real.sqrt R)) ^ (K + 2) =
          (2 + C8 * (1 + 1 / κ)) ^ (K + 2) * Real.exp (βR * Real.sqrt R) := by
      rw [mul_pow, ← Real.exp_nat_mul, hβRdef, ← mul_assoc]
    have hVν' : SCCutsPre.Vc G d W x ^ ν' ≤
        Real.exp (-(αR * (R : ℝ))) * Real.exp (-(αR * (R : ℝ))) *
          Real.sqrt (SCCutsPre.Vc G d W x) := by
      rw [Real.sqrt_eq_rpow]
      have hsplit : SCCutsPre.Vc G d W x ^ ν' =
          SCCutsPre.Vc G d W x ^ δ * SCCutsPre.Vc G d W x ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_add hVpos]; congr 1; rw [hδdef]; ring
      rw [hsplit]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hVpos.le _)
      calc SCCutsPre.Vc G d W x ^ δ
          ≤ (Real.exp (-(Real.log (d : ℝ) / c0 * (R : ℝ)))) ^ δ :=
            Real.rpow_le_rpow hVpos.le hVup_exp hδpos.le
        _ = Real.exp (-(Real.log (d : ℝ) / c0 * (R : ℝ)) * δ) := (Real.exp_mul _ _).symm
        _ = Real.exp (-(αR * (R : ℝ)) + -(αR * (R : ℝ))) := by congr 1; rw [hαRdef]; ring
        _ = Real.exp (-(αR * (R : ℝ))) * Real.exp (-(αR * (R : ℝ))) := Real.exp_add _ _
    have hR6 : (R : ℝ) ^ 6 * Real.exp (-(αR * (R : ℝ))) ≤ 720 / αR ^ 6 :=
      T41Aux.pow6_mul_exp_neg_le hαR (Nat.cast_nonneg R)
    have hexpR : Real.exp (βR * Real.sqrt R) * Real.exp (-(αR * (R : ℝ))) ≤
        Real.exp (βR ^ 2 / (4 * αR)) := by
      rw [← Real.exp_add, show βR * Real.sqrt R + -(αR * (R : ℝ)) = βR * Real.sqrt R - αR * R by ring]
      exact T41Aux.exp_sqrt_sub_lin_le hαR (Nat.cast_nonneg R)
    have hpt : ∀ θ ∈ parSet c0 K R,
        |termRes G d lam c0 W O R θ a₀ x σ| ≤ CR * Real.sqrt (SCCutsPre.Vc G d W x) := by
      intro θ hθ
      have hres := T41Aux.abs_termRes_le G hd hdeg hCs0 hCs hlo hc0 hρ0 hρ1 hκ hC8 hC4
        hν'0 hν'lt hCP4 hrow heStep hP4G hJ8G hθ hσ
      calc |termRes G d lam c0 W O R θ a₀ x σ|
          ≤ C4 * ((2 + C8 * (1 + 1 / κ)) * Real.exp (A * Real.sqrt R)) ^ (K + 2) *
              (CP4 ^ ν' * (Bc c0 K : ℝ) * (1 + (Bc c0 K : ℝ)) ^ 5 * (R : ℝ) ^ 6) *
              SCCutsPre.Vc G d W x ^ ν' := hres
        _ = C4 * (2 + C8 * (1 + 1 / κ)) ^ (K + 2) *
              (CP4 ^ ν' * (Bc c0 K : ℝ) * (1 + (Bc c0 K : ℝ)) ^ 5) *
              ((R : ℝ) ^ 6 * Real.exp (βR * Real.sqrt R)) *
              SCCutsPre.Vc G d W x ^ ν' := by rw [hM_res_eq]; ring
        _ ≤ C4 * (2 + C8 * (1 + 1 / κ)) ^ (K + 2) *
              (CP4 ^ ν' * (Bc c0 K : ℝ) * (1 + (Bc c0 K : ℝ)) ^ 5) *
              ((R : ℝ) ^ 6 * Real.exp (βR * Real.sqrt R)) *
              (Real.exp (-(αR * (R : ℝ))) * Real.exp (-(αR * (R : ℝ))) *
                Real.sqrt (SCCutsPre.Vc G d W x)) :=
            mul_le_mul_of_nonneg_left hVν' (by positivity)
        _ = C4 * (2 + C8 * (1 + 1 / κ)) ^ (K + 2) *
              (CP4 ^ ν' * (Bc c0 K : ℝ) * (1 + (Bc c0 K : ℝ)) ^ 5) *
              ((R : ℝ) ^ 6 * Real.exp (-(αR * (R : ℝ)))) *
              (Real.exp (βR * Real.sqrt R) * Real.exp (-(αR * (R : ℝ)))) *
              Real.sqrt (SCCutsPre.Vc G d W x) := by ring
        _ ≤ CR * Real.sqrt (SCCutsPre.Vc G d W x) := by
            rw [hCRdef]
            have hprod := mul_le_mul hR6 hexpR (by positivity) (by positivity)
            have hmul := mul_le_mul_of_nonneg_left hprod
              (show 0 ≤ C4 * (2 + C8 * (1 + 1 / κ)) ^ (K + 2) *
                (CP4 ^ ν' * (Bc c0 K : ℝ) * (1 + (Bc c0 K : ℝ)) ^ 5) by positivity)
            have hmul' := mul_le_mul_of_nonneg_right hmul (Real.sqrt_nonneg (SCCutsPre.Vc G d W x))
            simpa only [mul_assoc] using hmul'
    unfold avgPar
    rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))]
    calc ((parSet c0 K R).card : ℝ)⁻¹ * |∑ θ ∈ parSet c0 K R, termRes G d lam c0 W O R θ a₀ x σ|
        ≤ ((parSet c0 K R).card : ℝ)⁻¹ * ∑ θ ∈ parSet c0 K R, |termRes G d lam c0 W O R θ a₀ x σ| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.2 (Nat.cast_nonneg _))
      _ ≤ ((parSet c0 K R).card : ℝ)⁻¹ *
            ∑ _θ ∈ parSet c0 K R, (CR * Real.sqrt (SCCutsPre.Vc G d W x)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (inv_nonneg.2 (Nat.cast_nonneg _))
      _ = (((parSet c0 K R).card : ℝ)⁻¹ * ((parSet c0 K R).card : ℝ)) *
            (CR * Real.sqrt (SCCutsPre.Vc G d W x)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
      _ ≤ 1 * (CR * Real.sqrt (SCCutsPre.Vc G d W x)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          by_cases h0 : (parSet c0 K R).card = 0
          · simp [h0]
          · rw [inv_mul_cancel₀ (Nat.cast_ne_zero.2 h0)]
      _ = CR * Real.sqrt (SCCutsPre.Vc G d W x) := one_mul _

end CritFPTAS.SCBatches.N
