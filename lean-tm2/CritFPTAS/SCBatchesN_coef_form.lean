import CritFPTAS.SCBatchesStmts
import CritFPTAS.SCBatchesStmtsHb
import CritFPTAS.SCAngSSM
import CritFPTAS.SCTransportFinal
import CritFPTAS.WalksCycleA
import Mathlib.Analysis.MeanInequalities

/-!
# SC-BATCHES node [COEF-FORM] `coef_form`: proof (the frozen type `CoefFormStmt`)

Source: `proof/batches.md:174-193`. Inputs: [J8], [J9], [J11], [HB-BRIDGE].
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace CritFPTAS.SCBatches.N

open CritFPTAS.SCBatches

/-! ## Section 1: Analytic and elementary helpers -/

section analytic

private lemma Lp_sum_le {ι κ : Type*} [DecidableEq κ] (s : Finset ι) (t : Finset κ)
    (f : κ → ι → ℝ) {p : ℝ} (hp : 1 ≤ p) :
    (∑ i ∈ s, |∑ j ∈ t, f j i| ^ p) ^ (1 / p) ≤
      ∑ j ∈ t, (∑ i ∈ s, |f j i| ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  induction t using Finset.induction_on with
  | empty =>
    simp [Real.zero_rpow hp0.ne', Real.zero_rpow (inv_pos.2 hp0).ne']
  | insert a t' ha ih =>
    rw [Finset.sum_insert ha]
    have hstep : (∑ i ∈ s, |f a i + ∑ j ∈ t', f j i| ^ p) ^ (1 / p) ≤
        (∑ i ∈ s, |f a i| ^ p) ^ (1 / p) + (∑ i ∈ s, |∑ j ∈ t', f j i| ^ p) ^ (1 / p) :=
      Real.Lp_add_le s (f a) (fun i => ∑ j ∈ t', f j i) hp
    calc (∑ i ∈ s, |∑ j ∈ insert a t', f j i| ^ p) ^ (1 / p)
        = (∑ i ∈ s, |f a i + ∑ j ∈ t', f j i| ^ p) ^ (1 / p) := by
          congr 1; exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_insert ha]
      _ ≤ (∑ i ∈ s, |f a i| ^ p) ^ (1 / p) + (∑ i ∈ s, |∑ j ∈ t', f j i| ^ p) ^ (1 / p) := hstep
      _ ≤ (∑ i ∈ s, |f a i| ^ p) ^ (1 / p) + ∑ j ∈ t', (∑ i ∈ s, |f j i| ^ p) ^ (1 / p) := by
          gcongr

private lemma rpow_abs_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) {p : ℝ} (hp : 1 ≤ p) :
    |∑ i ∈ s, f i| ^ p ≤ (s.card : ℝ) ^ (p - 1) * ∑ i ∈ s, |f i| ^ p := by
  have hp0 : 0 ≤ p := by linarith
  calc |∑ i ∈ s, f i| ^ p ≤ (∑ i ∈ s, |f i|) ^ p :=
        Real.rpow_le_rpow (abs_nonneg _) (Finset.abs_sum_le_sum_abs f s) hp0
    _ ≤ (s.card : ℝ) ^ (p - 1) * ∑ i ∈ s, |f i| ^ p :=
        Real.rpow_sum_le_const_mul_sum_rpow s f hp

private lemma rpow_add_le_two_mul {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    (a + b) ^ p ≤ (2 : ℝ) ^ (p - 1) * (a ^ p + b ^ p) := by
  have h := Real.rpow_sum_le_const_mul_sum_rpow (Finset.univ : Finset Bool)
    (fun t => if t then a else b) hp
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, abs_of_nonneg ha,
    abs_of_nonneg hb, Finset.card_univ, Fintype.card_bool, Nat.cast_ofNat] at h
  exact h

private lemma geom_sum_le_inv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ j ∈ range n, r ^ j ≤ (1 - r)⁻¹ := by
  rw [geom_sum_eq hr1.ne]
  have h1 : 0 < 1 - r := by linarith
  have h2 : r ^ n - 1 ≤ 0 := by linarith [pow_le_one₀ hr0 hr1.le (n := n)]
  have h3 : (r ^ n - 1) / (r - 1) = (1 - r ^ n) / (1 - r) := by
    rw [← neg_div_neg_eq]; ring_nf
  rw [h3, div_le_iff₀ h1, inv_mul_cancel₀ h1.ne']
  linarith [pow_nonneg hr0 n]

private lemma one_add_div_pow_le_exp {C : ℝ} (hC : 0 ≤ C) {R n : ℕ} (hR : 1 ≤ R) :
    (1 + C / (R : ℝ)) ^ n ≤ Real.exp (C * (n : ℝ) / (R : ℝ)) := by
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hbase : 0 ≤ 1 + C / (R : ℝ) := by positivity
  calc (1 + C / (R : ℝ)) ^ n ≤ (Real.exp (C / (R : ℝ))) ^ n :=
        pow_le_pow_left₀ hbase (by linarith [Real.add_one_le_exp (C / (R : ℝ))]) n
    _ = Real.exp ((n : ℝ) * (C / (R : ℝ))) := (Real.exp_natCast_mul n _).symm
    _ = Real.exp (C * (n : ℝ) / (R : ℝ)) := by ring_nf

private lemma level_term_eq {d : ℕ} (hd : 2 ≤ d) (b : ℝ) (k : ℕ) (x : ℝ) :
    ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * x| ^ b = (d : ℝ) ^ ((b - 1) * (k : ℝ)) * |x| ^ b := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  rw [abs_mul, abs_of_pos (pow_pos hdpos k), Real.mul_rpow (pow_pos hdpos k).le (abs_nonneg x)]
  rw [← Real.rpow_natCast (d : ℝ) k, ← Real.rpow_mul hdpos.le]
  rw [inv_pow, ← Real.rpow_natCast (d : ℝ) k, ← Real.rpow_neg hdpos.le]
  rw [← mul_assoc, ← Real.rpow_add hdpos]
  congr 2; ring

private lemma betaStar_bounds {d : ℕ} (hd : 2 ≤ d) :
    0 < lamc d / (1 + lamc d) ∧ lamc d / (1 + lamc d) < 1 := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hl : 0 < lamc d := by
    unfold lamc; have : (0 : ℝ) < d := by linarith
    have : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    positivity
  exact ⟨div_pos hl (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

private lemma mul_exp_neg_le_inv {κ : ℝ} (hκ : 0 < κ) (x : ℝ) (hx : 0 ≤ x) :
    x * Real.exp (-(κ * x)) ≤ κ⁻¹ := by
  have hexp : κ * x ≤ Real.exp (κ * x) := by linarith [Real.add_one_le_exp (κ * x)]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  calc x = κ⁻¹ * (κ * x) := by field_simp [hκ.ne']
    _ ≤ κ⁻¹ * Real.exp (κ * x) := mul_le_mul_of_nonneg_left hexp (inv_nonneg.2 hκ.le)

private lemma rpow_one_div_mul_self {x b : ℝ} (hx : 0 ≤ x) (hb : 0 < b) :
    (x ^ (1 / b)) ^ b = x := by
  rw [← Real.rpow_mul hx, one_div_mul_cancel hb.ne', Real.rpow_one]

private lemma rpow_mul_one_div_self {x b : ℝ} (hx : 0 ≤ x) (hb : 0 < b) :
    (x ^ b) ^ (1 / b) = x := by
  rw [← Real.rpow_mul hx, mul_one_div_cancel hb.ne', Real.rpow_one]

private lemma sum_abs_rpow_eq_of_at_most_one {ι : Type*} (s : Finset ι) (f : ι → ℝ) {b : ℝ}
    (hb : 0 < b) (huniq : ∀ i ∈ s, ∀ j ∈ s, f i ≠ 0 → f j ≠ 0 → i = j) :
    |∑ i ∈ s, f i| ^ b = ∑ i ∈ s, |f i| ^ b := by
  by_cases h : ∃ i ∈ s, f i ≠ 0
  · obtain ⟨i₀, hi₀, hf₀⟩ := h
    have hzero : ∀ j ∈ s, j ≠ i₀ → f j = 0 := fun j hj hne => by
      by_contra hnz; exact hne (huniq j hj i₀ hi₀ hnz hf₀)
    rw [Finset.sum_eq_single i₀ hzero (fun h' => absurd hi₀ h')]
    rw [Finset.sum_eq_single i₀
      (fun j hj hne => by rw [hzero j hj hne, abs_zero, Real.zero_rpow hb.ne'])
      (fun h' => absurd hi₀ h')]
  · push Not at h
    have h1 : ∑ i ∈ s, f i = 0 := Finset.sum_eq_zero h
    have h2 : ∑ i ∈ s, |f i| ^ b = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [h i hi, abs_zero, Real.zero_rpow hb.ne']
    rw [h1, h2, abs_zero, Real.zero_rpow hb.ne']

private lemma sRow_bounds {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v)
    {a z : V} (hadj : G.Adj a z) :
    0 ≤ SCCutsPre.sRow (SCProb.hcMu G lam) a z ∧ SCCutsPre.sRow (SCProb.hcMu G lam) a z ≤ 1 := by
  set μ := SCProb.hcMu G lam
  have hμ0 : ∀ τ, 0 ≤ μ τ := SCPositive.hcMu_nonneg G hlam
  have hμ1 : ∑ τ, μ τ = 1 := SCPositive.hcMu_sum_one G hlam
  have hocc : ∀ (v : V) (τ : V → Bool), 0 ≤ SCCutsPre.occB v τ ∧ SCCutsPre.occB v τ ≤ 1 :=
    fun v τ => by unfold SCCutsPre.occB; split_ifs <;> norm_num
  have hwf : SCProb.hcWeight G lam (fun _ => false) = 1 := by
    have hocc0 : SCProb.occSet (fun _ : V => false) = ∅ := by ext v; simp [SCProb.occSet]
    have hind : IsIndep G (∅ : Finset V) := fun x hx => absurd hx (Finset.notMem_empty x)
    simp [SCProb.hcWeight, hocc0, hind]
  have hwnn : ∀ τ, 0 ≤ SCProb.hcWeight G lam τ := fun τ => by
    unfold SCProb.hcWeight; split_ifs
    · exact Finset.prod_nonneg fun v _ => hlam v
    · exact le_rfl
  have hZpos : 0 < ∑ τ, SCProb.hcWeight G lam τ := by
    have h1 : (1 : ℝ) ≤ ∑ τ, SCProb.hcWeight G lam τ := by
      rw [← hwf]; exact Finset.single_le_sum (fun τ _ => hwnn τ) (Finset.mem_univ _)
    linarith
  have hμf : 0 < μ (fun _ => false) := by
    change 0 < SCProb.hcWeight G lam (fun _ => false) / ∑ τ, SCProb.hcWeight G lam τ
    rw [hwf]; exact div_pos one_pos hZpos
  have hsub : 1 - SCCutsPre.Ex μ (SCCutsPre.occB a) =
      ∑ τ, μ τ * (1 - SCCutsPre.occB a τ) := by
    calc 1 - SCCutsPre.Ex μ (SCCutsPre.occB a)
        = (∑ τ, μ τ) - ∑ τ, μ τ * SCCutsPre.occB a τ := by rw [hμ1]; rfl
      _ = ∑ τ, (μ τ - μ τ * SCCutsPre.occB a τ) := by rw [← Finset.sum_sub_distrib]
      _ = ∑ τ, μ τ * (1 - SCCutsPre.occB a τ) := Finset.sum_congr rfl fun τ _ => by ring
  have hden_pos : 0 < 1 - SCCutsPre.Ex μ (SCCutsPre.occB a) := by
    rw [hsub]
    have hle := Finset.single_le_sum (f := fun τ => μ τ * (1 - SCCutsPre.occB a τ))
      (fun τ _ => mul_nonneg (hμ0 τ) (by linarith [(hocc a τ).2]))
      (Finset.mem_univ (fun _ => false))
    have h0 : SCCutsPre.occB a (fun _ => false) = 0 := by simp [SCCutsPre.occB]
    rw [h0] at hle; linarith
  have hnum_nn : 0 ≤ SCCutsPre.Ex μ (SCCutsPre.occB z) :=
    Finset.sum_nonneg fun τ _ => mul_nonneg (hμ0 τ) (hocc z τ).1
  have hnum_le : SCCutsPre.Ex μ (SCCutsPre.occB z) ≤ 1 - SCCutsPre.Ex μ (SCCutsPre.occB a) := by
    rw [hsub]
    refine Finset.sum_le_sum fun τ _ => ?_
    by_cases hz : τ z = true
    · by_cases ha : τ a = true
      · have hnot : ¬ IsIndep G (SCProb.occSet τ) := fun hind =>
          hind a (by simp [SCProb.occSet, ha]) z (by simp [SCProb.occSet, hz]) hadj
        have hμz : μ τ = 0 := by
          change SCProb.hcWeight G lam τ / ∑ τ', SCProb.hcWeight G lam τ' = 0
          simp [SCProb.hcWeight, hnot]
        simp [hμz]
      · have haf : τ a = false := Bool.eq_false_iff.2 ha
        simp [SCCutsPre.occB, hz, haf]
    · have hzf : τ z = false := Bool.eq_false_iff.2 hz
      have h0 : SCCutsPre.occB z τ = 0 := by simp [SCCutsPre.occB, hzf]
      rw [h0, mul_zero]; exact mul_nonneg (hμ0 τ) (by linarith [(hocc a τ).2])
  unfold SCCutsPre.sRow
  exact ⟨div_nonneg hnum_nn hden_pos.le, (div_le_one hden_pos).2 hnum_le⟩

private lemma cutCharge_nonneg' {d : ℕ} (hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V]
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
      (cutCharge_nonneg' hd G hdeg y)
  have hcard : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos_iff.2 ⟨x⟩
  have hgx : 0 < g x := by
    have h1 := SCPos0.posE_nonneg G d x
    have h2 : (0 : ℝ) < (Fintype.card V : ℝ)⁻¹ := inv_pos.2 hcard
    have h3 := cutCharge_nonneg' hd G hdeg x
    linarith
  have hSop_g : 0 < SCTransport.Sop G d g x :=
    lt_of_lt_of_le hgx (SCTransport.v0b_le_Sop G d g hg x)
  have hV0 : 0 < SCTransport.V0 G d (SCCutsPre.cutCharge G d) x := lt_min one_pos hSop_g
  have hSop_W : 0 ≤ SCTransport.Sop G d W x := SCTransport.v0b_Sop_nonneg G d W hW x
  unfold SCCutsPre.Vc SCTransport.Vfun
  exact lt_min one_pos (by linarith)

private lemma Rsc_le_c0_mul_rx {d : ℕ} (hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1)
    {c0 : ℝ} (hc0 : 0 < c0) {W : V → ℝ} (hW : ∀ z, 0 ≤ W z) (x : V)
    (hR2 : 2 ≤ Rsc G d c0 W x) :
    (Rsc G d c0 W x : ℝ) ≤ c0 * (SCCutsPre.rx G d W x : ℝ) := by
  have hv := Vc_pos_and_le_one hd G hdeg hW x
  set v := SCCutsPre.Vc G d W x
  set s := SCTransport.scIdx d c0 v
  have hs1 : 1 ≤ s := by
    by_contra h0
    have hs0 : s = 0 := by omega
    unfold Rsc at hR2
    change 2 ≤ 2 ^ s at hR2
    rw [hs0] at hR2; omega
  have hsb := (SCTransport.scale_bounds hd hc0 hv.1 hv.2).2 hs1
  have hR_eq : (Rsc G d c0 W x : ℝ) = (2 : ℝ) ^ s := by
    unfold Rsc; push_cast; rfl
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hdpos : (0 : ℝ) < d := by linarith
  have hinv : (d : ℝ) ^ ((Rsc G d c0 W x : ℝ) / c0) ≤ 1 / v := by
    rw [one_div, le_inv_comm₀ (Real.rpow_pos_of_pos hdpos _) hv.1,
      ← Real.rpow_neg hdpos.le, ← neg_div, hR_eq]
    exact hsb
  have hlog : (Rsc G d c0 W x : ℝ) / c0 ≤ Real.logb (d : ℝ) (1 / v) := by
    have := Real.logb_le_logb_of_le hd1 (Real.rpow_pos_of_pos hdpos _) hinv
    rwa [Real.logb_rpow hdpos hd1.ne'] at this
  have hceil : Real.logb (d : ℝ) (1 / v) ≤ (SCCutsPre.rx G d W x : ℝ) :=
    Nat.le_ceil _
  exact (div_le_iff₀ hc0).1 (hlog.trans hceil) |>.trans_eq (mul_comm _ _)

private lemma parSet_nonempty {c0 : ℝ} (hc0 : 0 < c0) (hc0h : c0 ≤ 1 / 2) {K R : ℕ}
    (hR : 1 ≤ R) : (parSet c0 K R).Nonempty := by
  have hlen_ne : (lenSet c0 R).Nonempty := by
    set lo := ⌈5 * (R : ℝ) / c0⌉₊
    set hi := ⌊10 * (R : ℝ) / c0⌋₊
    have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
    have hdiff : (lo : ℝ) + 1 ≤ 10 * (R : ℝ) / c0 := by
      have hceil : (lo : ℝ) < 5 * (R : ℝ) / c0 + 1 := Nat.ceil_lt_add_one (by positivity)
      have hgap : (2 : ℝ) ≤ 5 * (R : ℝ) / c0 := by
        rw [le_div_iff₀ hc0]; nlinarith
      have h10 : 10 * (R : ℝ) / c0 = 2 * (5 * (R : ℝ) / c0) := by ring
      linarith
    have hlo_hi : lo + 1 ≤ hi := by
      exact Nat.le_floor (by push_cast; exact hdiff)
    rcases Nat.even_or_odd lo with hev | ⟨k, hk⟩
    · exact ⟨lo, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨le_rfl, by omega⟩, hev⟩⟩
    · refine ⟨lo + 1, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, hlo_hi⟩, ?_⟩⟩
      exact ⟨k + 1, by omega⟩
  have hdep_ne : (depSet R).Nonempty :=
    ⟨2 * R, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩⟩
  unfold parSet
  refine Finset.Nonempty.product ?_ ?_
  · exact Fintype.piFinset_nonempty.2 fun _ => hlen_ne
  · exact Fintype.piFinset_nonempty.2 fun _ => Fintype.piFinset_nonempty.2 fun _ => hdep_ne

end analytic

/-! ## Section 2: Contiguity and indexing of `batches`, `batAt`, `batOf`, `batEnd` -/

section batches

/-- Consecutive non-empty batches tiling `[a, b)`. -/
private def Contig (a b : ℕ) : List Bat → Prop
  | [] => a = b
  | B :: L => B.start = a ∧ 1 ≤ B.len ∧ Contig (B.start + B.len) b L

private lemma Contig.append {a b c : ℕ} {L₁ L₂ : List Bat}
    (h1 : Contig a b L₁) (h2 : Contig b c L₂) : Contig a c (L₁ ++ L₂) := by
  induction L₁ generalizing a with
  | nil => simp only [Contig] at h1; simpa [h1] using h2
  | cons B L ih => exact ⟨h1.1, h1.2.1, ih h1.2.2⟩

private lemma Contig.head_start {a b : ℕ} {L : List Bat} (h : Contig a b L) (hne : 0 < L.length) :
    L[0].start = a := by
  cases L with
  | nil => simp at hne
  | cons B L' => exact h.1

private lemma Contig.len_pos {a b : ℕ} {L : List Bat} (h : Contig a b L) :
    ∀ i (hi : i < L.length), 1 ≤ L[i].len := by
  induction L generalizing a with
  | nil => intro i hi; simp at hi
  | cons B L' ih =>
    intro i hi
    cases i with
    | zero => exact h.2.1
    | succ i' => exact ih h.2.2 i' (by simpa using hi)

private lemma Contig.step {a b : ℕ} {L : List Bat} (h : Contig a b L) :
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

private lemma Contig.last_end {a b : ℕ} {L : List Bat} (h : Contig a b L) (hne : 0 < L.length) :
    L[L.length - 1].start + L[L.length - 1].len = b := by
  induction L generalizing a with
  | nil => simp at hne
  | cons B L' ih =>
    cases L' with
    | nil =>
      simp only [Contig] at h
      simpa using h.2.2
    | cons B2 L'' =>
      exact ih h.2.2 (by simp)

private lemma Contig.mono_start {a b : ℕ} {L : List Bat} (h : Contig a b L) :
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

private lemma Contig.add_len_le_start {a b : ℕ} {L : List Bat} (h : Contig a b L)
    {i j : ℕ} (hi : i < L.length) (hj : j < L.length) (hlt : i < j) :
    L[i].start + L[i].len ≤ L[j].start := by
  have hi1 : i + 1 < L.length := by omega
  rw [h.step i hi1]
  exact h.mono_start hi1 hj (by omega)

private lemma Contig.end_le {a b : ℕ} {L : List Bat} (h : Contig a b L)
    {i : ℕ} (hi : i < L.length) : L[i].start + L[i].len ≤ b := by
  by_cases hlast : i = L.length - 1
  · subst hlast; exact (h.last_end (by omega)).le
  · have h1 := h.add_len_le_start hi (by omega : L.length - 1 < L.length) (by omega)
    have h2 := h.last_end (by omega)
    omega

private lemma blkStart_zero {K NB : ℕ} (θ : RPar K NB) : blkStart θ 0 = 0 := by
  unfold blkStart; simp

private lemma blkStart_succ {K NB : ℕ} (θ : RPar K NB) (h : Fin K) :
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

private lemma blkStart_mono {K NB : ℕ} (θ : RPar K NB) {h₁ h₂ : ℕ} (hle : h₁ ≤ h₂) :
    blkStart θ h₁ ≤ blkStart θ h₂ := by
  unfold blkStart
  refine Finset.sum_le_sum fun h' _ => ?_
  split_ifs <;> omega

private lemma blockBats_contig {K NB : ℕ} (R : ℕ) (hR : 1 ≤ R) (θ : RPar K NB)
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
        have h1 : r + 1 ≤ (ℓ + R - 1) / R := hr
        have h2 : (r + 1) * R ≤ ℓ + R - 1 := (Nat.le_div_iff_mul_le (by omega)).1 h1
        have : (r + 1) * R = r * R + R := by ring
        omega
      rw [List.range_succ, List.map_append]
      have hih := ih (by omega)
      rw [min_eq_left (Nat.le_of_lt hrlt)] at hih
      refine hih.append ?_
      simp only [List.map_cons, List.map_nil, Contig, true_and]
      refine ⟨?_, ?_⟩
      · omega
      · have : (r + 1) * R = r * R + R := by ring
        omega
  have hfin := hstep m le_rfl
  rwa [min_eq_right hm_ge] at hfin

private lemma parSet_len_bounds {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) (h : Fin K) :
    1 ≤ θ.1 h ∧ (θ.1 h : ℝ) ≤ 10 * (R : ℝ) / c0 := by
  have h1 : θ.1 ∈ Fintype.piFinset (fun _ : Fin K => lenSet c0 R) := (Finset.mem_product.1 hθ).1
  have h2 : θ.1 h ∈ lenSet c0 R := (Fintype.mem_piFinset.1 h1) h
  have h3 := Finset.mem_Icc.1 (Finset.mem_filter.1 h2).1
  have h4 : (0 : ℝ) < 5 * (R : ℝ) / c0 := by positivity
  have h5 : 0 < ⌈5 * (R : ℝ) / c0⌉₊ := Nat.ceil_pos.2 h4
  refine ⟨by omega, ?_⟩
  exact (Nat.cast_le.2 h3.2).trans (Nat.floor_le (by positivity))

private lemma batches_contig {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) :
    Contig 0 (totLen θ) (batches R θ) := by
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
      exact (ih (by omega)).append
        (blockBats_contig R hR θ ⟨n, hn'⟩ (parSet_len_bounds hc0 hR hθ ⟨n, hn'⟩).1)
  have hK := hpref K le_rfl
  rwa [List.take_of_length_le (by simp)] at hK

private lemma batAt_eq_getElem {K NB : ℕ} (R : ℕ) (θ : RPar K NB) {k : ℕ} (hk : k < nBat R θ) :
    batAt R θ k = (batches R θ)[k] := by
  unfold batAt; exact List.getD_eq_getElem _ _ hk

/-- Endpoint of the first `m` batches (`batEnd m = (batAt m).start` for `m < nBat`, else `totLen`). -/
private def batEnd {K NB : ℕ} (R : ℕ) (θ : RPar K NB) (m : ℕ) : ℕ :=
  if m < nBat R θ then (batAt R θ m).start else totLen θ

private lemma batEnd_zero {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) : batEnd R θ 0 = 0 := by
  have hc := batches_contig hc0 hR hθ
  unfold batEnd
  split_ifs with h0
  · rw [batAt_eq_getElem R θ h0]; exact hc.head_start h0
  · have hnil : batches R θ = [] := List.eq_nil_of_length_eq_zero (by unfold nBat at h0; omega)
    rw [hnil] at hc; exact hc.symm

private lemma batEnd_nBat {K NB : ℕ} (R : ℕ) (θ : RPar K NB) :
    batEnd R θ (nBat R θ) = totLen θ := by
  simp [batEnd]

private lemma batEnd_lt {K NB : ℕ} (R : ℕ) (θ : RPar K NB) {k : ℕ} (hk : k < nBat R θ) :
    batEnd R θ k = (batAt R θ k).start := by
  simp [batEnd, hk]

private lemma batEnd_succ {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {k : ℕ} (hk : k < nBat R θ) :
    batEnd R θ (k + 1) = (batAt R θ k).start + (batAt R θ k).len := by
  have hc := batches_contig hc0 hR hθ
  unfold batEnd
  split_ifs with h1
  · rw [batAt_eq_getElem R θ h1, batAt_eq_getElem R θ hk]
    exact (hc.step k h1).symm
  · have hlast : k = (batches R θ).length - 1 := by unfold nBat at hk h1; omega
    rw [batAt_eq_getElem R θ hk]
    have := hc.last_end (by unfold nBat at hk; omega)
    simpa [hlast] using this.symm

private lemma batEnd_le_totLen {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {m : ℕ} (hm : m ≤ nBat R θ) :
    batEnd R θ m ≤ totLen θ := by
  have hc := batches_contig hc0 hR hθ
  unfold batEnd
  split_ifs with hlt
  · rw [batAt_eq_getElem R θ hlt]
    have := hc.end_le hlt; omega
  · exact le_rfl

private lemma batEnd_mono {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {m₁ m₂ : ℕ}
    (h12 : m₁ ≤ m₂) (hm2 : m₂ ≤ nBat R θ) : batEnd R θ m₁ ≤ batEnd R θ m₂ := by
  induction m₂ with
  | zero =>
    have : m₁ = 0 := by omega
    subst this; exact le_rfl
  | succ m₂ ih =>
    rcases h12.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have hle := ih (by omega) (by omega)
      rw [batEnd_succ hc0 hR hθ (by omega), ← batEnd_lt R θ (by omega)]
      omega

private lemma batAt_bounds {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {k : ℕ} (hk : k < nBat R θ) :
    1 ≤ (batAt R θ k).len ∧ (batAt R θ k).len ≤ R ∧
      2 * R ≤ (batAt R θ k).dep ∧ (batAt R θ k).dep ≤ 3 * R ∧
      (batAt R θ k).blk < K ∧
      blkStart θ (batAt R θ k).blk ≤ (batAt R θ k).start ∧
      (batAt R θ k).start + (batAt R θ k).len ≤ blkStart θ ((batAt R θ k).blk + 1) := by
  have hmem : batAt R θ k ∈ batches R θ := by
    rw [batAt_eq_getElem R θ hk]; exact List.getElem_mem hk
  have hlen1 : 1 ≤ (batAt R θ k).len := by
    have hc := batches_contig hc0 hR hθ
    rw [batAt_eq_getElem R θ hk]; exact hc.len_pos k hk
  unfold batches at hmem
  rw [List.mem_flatMap] at hmem
  obtain ⟨h, _, hbmem⟩ := hmem
  rw [List.mem_map] at hbmem
  obtain ⟨b, hbmem, hBeq⟩ := hbmem
  rw [List.mem_range] at hbmem
  rw [← hBeq] at hlen1 ⊢
  have h2 : θ.2 ∈ Fintype.piFinset
      (fun _ : Fin K => Fintype.piFinset (fun _ : Fin (nbMax c0) => depSet R)) :=
    (Finset.mem_product.1 hθ).2
  have hdep : 2 * R ≤ depAt θ R h b ∧ depAt θ R h b ≤ 3 * R := by
    unfold depAt
    split_ifs with hb
    · exact Finset.mem_Icc.1 ((Fintype.mem_piFinset.1 ((Fintype.mem_piFinset.1 h2) h)) ⟨b, hb⟩)
    · omega
  have hblk_end : blkStart θ h.1 + b * R + min R (θ.1 h - b * R) ≤ blkStart θ (h.1 + 1) := by
    rw [blkStart_succ θ h]
    have hlt : b * R < θ.1 h := by
      have h1 : b + 1 ≤ (θ.1 h + R - 1) / R := hbmem
      have h2' : (b + 1) * R ≤ θ.1 h + R - 1 := (Nat.le_div_iff_mul_le (by omega)).1 h1
      have : (b + 1) * R = b * R + R := by ring
      omega
    omega
  exact ⟨hlen1, Nat.min_le_left _ _, hdep.1, hdep.2, h.2, Nat.le_add_right _ _, hblk_end⟩

private lemma batOf_eq {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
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

private lemma exists_bat_covering {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {m s : ℕ} (hm : m ≤ nBat R θ)
    (hs : s < batEnd R θ m) :
    ∃ k' < m, (batAt R θ k').start ≤ s ∧ s < (batAt R θ k').start + (batAt R θ k').len := by
  induction m with
  | zero => rw [batEnd_zero hc0 hR hθ] at hs; omega
  | succ m ih =>
    have hm' : m < nBat R θ := by omega
    rw [batEnd_succ hc0 hR hθ hm'] at hs
    by_cases hle : (batAt R θ m).start ≤ s
    · exact ⟨m, Nat.lt_succ_self m, hle, hs⟩
    · have hs' : s < batEnd R θ m := by rw [batEnd_lt R θ hm']; omega
      obtain ⟨k', hk', h1, h2⟩ := ih (by omega) hs'
      exact ⟨k', by omega, h1, h2⟩

private lemma totLen_le_Bc {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) :
    totLen θ ≤ Bc c0 K * R := by
  have hreal : (totLen θ : ℝ) ≤ (Bc c0 K : ℝ) * (R : ℝ) := by
    have hsum : (totLen θ : ℝ) = ∑ h : Fin K, (θ.1 h : ℝ) := by
      unfold totLen blkStart
      push_cast
      exact Finset.sum_congr rfl fun h _ => by simp [h.2]
    rw [hsum]
    calc ∑ h : Fin K, (θ.1 h : ℝ)
        ≤ ∑ _h : Fin K, (10 * (R : ℝ) / c0) :=
          Finset.sum_le_sum fun h _ => (parSet_len_bounds hc0 hR hθ h).2
      _ = (K : ℝ) * (10 * (R : ℝ) / c0) := by simp
      _ ≤ (11 * (K : ℝ) / c0) * (R : ℝ) := by
          have : (K : ℝ) * (10 * (R : ℝ) / c0) = (10 * (K : ℝ) / c0) * (R : ℝ) := by ring
          rw [this]
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg R)
          rw [div_le_div_iff_of_pos_right hc0]
          nlinarith [Nat.cast_nonneg (α := ℝ) K]
      _ ≤ (Bc c0 K : ℝ) * (R : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg R)
          unfold Bc; push_cast
          linarith [Nat.le_ceil (11 * (K : ℝ) / c0)]
  exact_mod_cast hreal

private lemma nBat_le {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) :
    nBat R θ ≤ K * nbMax c0 := by
  unfold nBat batches
  rw [List.length_flatMap]
  have hmap : ∀ h : Fin K,
      ((List.range (nbIn R (θ.1 h))).map (fun b =>
        (⟨h.1, blkStart θ h.1 + b * R, min R (θ.1 h - b * R), depAt θ R h b,
          decide (b + 1 = nbIn R (θ.1 h))⟩ : Bat))).length ≤ nbMax c0 := by
    intro h
    rw [List.length_map, List.length_range]
    have hlen := (parSet_len_bounds hc0 hR hθ h).2
    have hle_mul : θ.1 h ≤ ⌈10 / c0⌉₊ * R := by
      have : (θ.1 h : ℝ) ≤ (⌈10 / c0⌉₊ : ℝ) * (R : ℝ) := by
        calc (θ.1 h : ℝ) ≤ 10 * (R : ℝ) / c0 := hlen
          _ = (10 / c0) * (R : ℝ) := by ring
          _ ≤ (⌈10 / c0⌉₊ : ℝ) * (R : ℝ) :=
              mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg R)
      exact_mod_cast this
    unfold nbIn nbMax
    have hdiv : (θ.1 h + R - 1) / R ≤ ⌈10 / c0⌉₊ := by
      have h1 : θ.1 h + R - 1 < (⌈10 / c0⌉₊ + 1) * R := by
        have : (⌈10 / c0⌉₊ + 1) * R = ⌈10 / c0⌉₊ * R + R := by ring
        omega
      have := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      omega
    omega
  calc ((List.finRange K).map _).sum
      ≤ ((List.finRange K).map (fun _ => nbMax c0)).sum :=
        List.sum_le_sum fun h _ => hmap h
    _ = K * nbMax c0 := by simp

private lemma batAt_blk_mono {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {k₁ k₂ : ℕ}
    (h12 : k₁ ≤ k₂) (hk2 : k₂ < nBat R θ) : (batAt R θ k₁).blk ≤ (batAt R θ k₂).blk := by
  by_contra hlt
  push Not at hlt
  have hk1n : k₁ < nBat R θ := by omega
  have hb1 := batAt_bounds hc0 hR hθ hk1n
  have hb2 := batAt_bounds hc0 hR hθ hk2
  have hst : (batAt R θ k₁).start ≤ (batAt R θ k₂).start := by
    have hc := batches_contig hc0 hR hθ
    rw [batAt_eq_getElem R θ hk1n, batAt_eq_getElem R θ hk2]
    exact hc.mono_start hk1n hk2 h12
  have hbm : blkStart θ ((batAt R θ k₂).blk + 1) ≤ blkStart θ (batAt R θ k₁).blk :=
    blkStart_mono θ (by omega)
  omega

private lemma prod_Ico_batches {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {m : ℕ} (hm : m ≤ nBat R θ)
    (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℝ) :
    ∏ k' ∈ (range m).filter P, ∏ s ∈ Ico (batEnd R θ k') (batEnd R θ (k' + 1)), f s =
      ∏ s ∈ (Ico 0 (batEnd R θ m)).filter (fun s => P (batOf R θ s)), f s := by
  induction m with
  | zero =>
    rw [batEnd_zero hc0 hR hθ]; simp
  | succ m ih =>
    have hm' : m < nBat R θ := by omega
    have hle : batEnd R θ m ≤ batEnd R θ (m + 1) := batEnd_mono hc0 hR hθ (by omega) hm
    have hsplit : Ico 0 (batEnd R θ (m + 1)) =
        Ico 0 (batEnd R θ m) ∪ Ico (batEnd R θ m) (batEnd R θ (m + 1)) := by
      ext s; simp only [Finset.mem_Ico, Finset.mem_union]; omega
    have hdisj : Disjoint (Ico 0 (batEnd R θ m)) (Ico (batEnd R θ m) (batEnd R θ (m + 1))) := by
      rw [Finset.disjoint_left]; intro s h1 h2
      rw [Finset.mem_Ico] at h1 h2; omega
    rw [hsplit, Finset.filter_union,
      Finset.prod_union (Finset.disjoint_filter_filter hdisj),
      ← ih (by omega), Finset.range_add_one, Finset.filter_insert]
    have hbof : ∀ s ∈ Ico (batEnd R θ m) (batEnd R θ (m + 1)), batOf R θ s = m := by
      intro s hs
      rw [Finset.mem_Ico, batEnd_lt R θ hm', batEnd_succ hc0 hR hθ hm'] at hs
      exact batOf_eq hc0 hR hθ hm' hs.1 hs.2
    split_ifs with hPm
    · rw [Finset.prod_insert (by simp)]
      have hflt : (Ico (batEnd R θ m) (batEnd R θ (m + 1))).filter (fun s => P (batOf R θ s)) =
          Ico (batEnd R θ m) (batEnd R θ (m + 1)) :=
        Finset.filter_true_of_mem fun s hs => by rw [hbof s hs]; exact hPm
      rw [hflt, mul_comm]
    · have hflt : (Ico (batEnd R θ m) (batEnd R θ (m + 1))).filter (fun s => P (batOf R θ s)) = ∅ :=
        Finset.filter_false_of_mem fun s hs => by rw [hbof s hs]; exact hPm
      rw [hflt, Finset.prod_empty, mul_one]

private lemma batAt_batOf_blk_iff {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {s h : ℕ} (hs : s < totLen θ) :
    (batAt R θ (batOf R θ s)).blk = h ↔ blkStart θ h ≤ s ∧ s < blkStart θ (h + 1) := by
  obtain ⟨k', hk', h1, h2⟩ := exists_bat_covering hc0 hR hθ le_rfl (by rwa [batEnd_nBat])
  have hbof : batOf R θ s = k' := batOf_eq hc0 hR hθ hk' h1 h2
  rw [hbof]
  have hb := batAt_bounds hc0 hR hθ hk'
  constructor
  · rintro rfl; omega
  · rintro ⟨hs1, hs2⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := blkStart_mono θ (show (batAt R θ k').blk + 1 ≤ h by omega); omega
    · have := blkStart_mono θ (show h + 1 ≤ (batAt R θ k').blk by omega); omega

end batches

/-! ## Section 3: Route prefixes, `extSet`, prefix-determinedness, and local [J7] bound -/

section routes

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma rtPre_props {a₀ x : V} {M : ℕ} {u : List V} (hu : u ∈ rtPre G a₀ x M) :
    u.head? = some x ∧ u.Nodup ∧ u.IsChain G.Adj ∧ u.length = M + 1 ∧ a₀ ∉ u := by
  rw [rtPre, Finset.mem_filter, Walks.mem_pfrom] at hu
  exact ⟨hu.1.1, hu.1.2.1, hu.1.2.2, hu.2.1, hu.2.2⟩

private lemma vtx_eq_getElem {x : V} {u : List V} {t : ℕ} (ht : t < u.length) :
    vtx x u t = u[t] := by
  unfold vtx; exact List.getD_eq_getElem u x ht

private lemma prd_eq_getElem {a₀ : V} {u : List V} {t : ℕ} (ht0 : 1 ≤ t) (ht : t - 1 < u.length) :
    prd a₀ u t = u[t - 1] := by
  unfold prd; rw [if_neg (by omega)]; exact List.getD_eq_getElem u a₀ ht

private lemma vtx_zero_eq {x : V} {u : List V} (hh : u.head? = some x) :
    vtx x u 0 = x := by
  cases u with
  | nil => simp at hh
  | cons v vs => simp only [List.head?_cons, Option.some.injEq] at hh; simp [vtx, hh]

private lemma getLastD_eq_getElem_of_length {α : Type*} {q : List α} {n : ℕ} (dflt : α)
    (h : q.length = n + 1) : q.getLastD dflt = q[n]'(by omega) := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
  have h1 : q.length - 1 = n := by omega
  rw [h1, List.getElem?_eq_getElem (by omega)]; rfl

private lemma rtPre_adj_prd_vtx {a₀ x : V} (hadj : G.Adj a₀ x) {M : ℕ} {u : List V}
    (hu : u ∈ rtPre G a₀ x M) {t : ℕ} (ht : t ≤ M) :
    G.Adj (prd a₀ u t) (vtx x u t) := by
  obtain ⟨hh, _, hch, hlen, _⟩ := rtPre_props G hu
  cases t with
  | zero => rw [vtx_zero_eq hh]; simpa [prd] using hadj
  | succ t' =>
    rw [prd_eq_getElem (by omega) (by omega), vtx_eq_getElem (by omega)]
    exact List.isChain_iff_getElem.1 hch t' (by omega)

private lemma rtPre_next_mem_kidsF {a₀ x : V} {M : ℕ} {u : List V}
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
      intro heq; exact ha0 (heq ▸ List.getElem_mem (by omega))
    | succ t' =>
      rw [vtx_eq_getElem (by omega), prd_eq_getElem (by omega) (by omega)]
      intro heq
      have := (List.nodup_iff_injective_getElem.1 hnd) (a₁ := ⟨t' + 2, by omega⟩)
        (a₂ := ⟨t', by omega⟩) heq
      simp at this
  · rw [vtx_eq_getElem (by omega), vtx_eq_getElem (by omega)]
    exact List.isChain_iff_getElem.1 hch t (by omega)

private lemma rtPre_take {a₀ x : V} {M M' : ℕ} {u : List V} (hu : u ∈ rtPre G a₀ x M)
    (hle : M' ≤ M) : u.take (M' + 1) ∈ rtPre G a₀ x M' := by
  obtain ⟨hh, hnd, hch, hlen, ha0⟩ := rtPre_props G hu
  unfold rtPre
  rw [Finset.mem_filter, Walks.mem_pfrom]
  refine ⟨⟨?_, hnd.take, hch.take _⟩, ?_, fun h => ha0 (List.mem_of_mem_take h)⟩
  · rw [List.head?_take, if_neg (by omega)]; exact hh
  · rw [List.length_take]; omega

private lemma rtPre_zero_card_le {a₀ x : V} : (rtPre G a₀ x 0).card ≤ 1 := by
  refine Finset.card_le_one.2 fun u₁ h1 u₂ h2 => ?_
  obtain ⟨hh1, _, _, hl1, _⟩ := rtPre_props G h1
  obtain ⟨hh2, _, _, hl2, _⟩ := rtPre_props G h2
  cases u₁ with
  | nil => simp at hl1
  | cons a₁ t₁ =>
    cases t₁ with
    | cons _ _ => simp at hl1
    | nil =>
      cases u₂ with
      | nil => simp at hl2
      | cons a₂ t₂ =>
        cases t₂ with
        | cons _ _ => simp at hl2
        | nil =>
          simp only [List.head?_cons, Option.some.injEq] at hh1 hh2
          rw [hh1, hh2]

private lemma mem_extSet_iff {a₀ x : V} {M j : ℕ} {u u' : List V}
    (hu : u ∈ rtPre G a₀ x M) :
    u' ∈ extSet G a₀ x u j ↔ u' ∈ rtPre G a₀ x (M + j) ∧ u'.take (M + 1) = u := by
  have hlen : u.length = M + 1 := (rtPre_props G hu).2.2.2.1
  unfold extSet
  rw [Finset.mem_filter, hlen, show M + 1 - 1 + j = M + j by omega]
  constructor
  · rintro ⟨hu', hpref⟩
    refine ⟨hu', ?_⟩
    obtain ⟨t, rfl⟩ := hpref
    rw [List.take_left' hlen]
  · rintro ⟨hu', htake⟩
    refine ⟨hu', ?_⟩
    rw [← htake]
    exact List.take_prefix (M + 1) u'

private lemma getElem_eq_of_take_eq {α : Type*} {u' u : List α} {n i : ℕ}
    (ht : u'.take n = u) (hi1 : i < u'.length) (hi2 : i < u.length) (hin : i < n) :
    u'[i]'hi1 = u[i]'hi2 := by
  have h := congrArg (fun l => l[i]?) ht
  rw [List.getElem?_take_of_lt hin, List.getElem?_eq_getElem hi1,
    List.getElem?_eq_getElem hi2] at h
  exact Option.some.inj h

private lemma extSet_zero {a₀ x : V} {M : ℕ} {u : List V} (hu : u ∈ rtPre G a₀ x M) :
    extSet G a₀ x u 0 = {u} := by
  ext u'
  rw [mem_extSet_iff G hu, add_zero, Finset.mem_singleton]
  constructor
  · rintro ⟨hu', htake⟩
    have hl : u'.length = M + 1 := (rtPre_props G hu').2.2.2.1
    rw [← htake, List.take_of_length_le (by omega)]
  · rintro rfl
    have hl := (rtPre_props G hu).2.2.2.1
    exact ⟨hu, List.take_of_length_le (by omega)⟩

private lemma sum_rtPre_split {a₀ x : V} (M j : ℕ) (f : List V → ℝ) :
    ∑ u' ∈ rtPre G a₀ x (M + j), f u' =
      ∑ u ∈ rtPre G a₀ x M, ∑ u' ∈ extSet G a₀ x u j, f u' := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := rtPre G a₀ x (M + j)) (t := rtPre G a₀ x M)
    (g := fun u' => u'.take (M + 1)) (fun u' hu' => rtPre_take G hu' (Nat.le_add_right M j))]
  refine Finset.sum_congr rfl fun u hu => ?_
  congr 1; ext u'
  rw [Finset.mem_filter, mem_extSet_iff G hu]

private lemma sum_extSet_split {a₀ x : V} {M : ℕ} {u : List V} (hu : u ∈ rtPre G a₀ x M)
    (j₁ j₂ : ℕ) (f : List V → ℝ) :
    ∑ u' ∈ extSet G a₀ x u (j₁ + j₂), f u' =
      ∑ w ∈ extSet G a₀ x u j₁, ∑ u' ∈ extSet G a₀ x w j₂, f u' := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := extSet G a₀ x u (j₁ + j₂))
    (t := extSet G a₀ x u j₁) (g := fun u' => u'.take (M + j₁ + 1)) ?_]
  · refine Finset.sum_congr rfl fun w hw => ?_
    have hw_rt : w ∈ rtPre G a₀ x (M + j₁) := ((mem_extSet_iff G hu).1 hw).1
    have hw_take : w.take (M + 1) = u := ((mem_extSet_iff G hu).1 hw).2
    congr 1; ext u'
    rw [Finset.mem_filter, mem_extSet_iff G hu, mem_extSet_iff G hw_rt]
    have hadd : M + (j₁ + j₂) = M + j₁ + j₂ := by omega
    rw [hadd]
    constructor
    · rintro ⟨⟨hu', _⟩, hwt⟩; exact ⟨hu', hwt⟩
    · rintro ⟨hu', hwt⟩
      refine ⟨⟨hu', ?_⟩, hwt⟩
      rw [← hw_take, ← hwt, List.take_take, Nat.min_eq_left (by omega)]
  · intro u' hu'
    rw [mem_extSet_iff G hu] at hu' ⊢
    refine ⟨rtPre_take G hu'.1 (by omega), ?_⟩
    rw [List.take_take, Nat.min_eq_left (by omega), hu'.2]

private lemma card_extSet_one_le {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1) {a₀ x : V}
    (hadj : G.Adj a₀ x) {M : ℕ} {u : List V} (hu : u ∈ rtPre G a₀ x M) :
    (extSet G a₀ x u 1).card ≤ d := by
  have hlen : u.length = M + 1 := (rtPre_props G hu).2.2.2.1
  have hmaps : ∀ u' ∈ extSet G a₀ x u 1,
      u'.getLastD x ∈ kidsF G (prd a₀ u M) (vtx x u M) := by
    intro u' hu'
    rw [mem_extSet_iff G hu] at hu'
    have hlen' : u'.length = M + 2 := (rtPre_props G hu'.1).2.2.2.1
    have hlast : u'.getLastD x = vtx x u' (M + 1) := by
      rw [getLastD_eq_getElem_of_length x hlen', vtx_eq_getElem (by omega)]
    have hv_eq : vtx x u' M = vtx x u M := by
      rw [vtx_eq_getElem (by omega), vtx_eq_getElem (by omega)]
      exact getElem_eq_of_take_eq hu'.2 (by omega) (by omega) (by omega)
    have hp_eq : prd a₀ u' M = prd a₀ u M := by
      cases M with
      | zero => simp [prd]
      | succ M' =>
        rw [prd_eq_getElem (by omega) (by omega), prd_eq_getElem (by omega) (by omega)]
        exact getElem_eq_of_take_eq hu'.2 (by omega) (by omega) (by omega)
    rw [hlast, ← hv_eq, ← hp_eq]
    exact rtPre_next_mem_kidsF G hu'.1 (by omega)
  have hinj : Set.InjOn (fun u' : List V => u'.getLastD x) (extSet G a₀ x u 1 : Set (List V)) := by
    intro u₁ h1 u₂ h2 heq
    rw [Finset.mem_coe, mem_extSet_iff G hu] at h1 h2
    have hl1 : u₁.length = M + 2 := (rtPre_props G h1.1).2.2.2.1
    have hl2 : u₂.length = M + 2 := (rtPre_props G h2.1).2.2.2.1
    apply List.ext_getElem (by omega)
    intro i hi1 hi2
    by_cases hlt : i < M + 1
    · have e1 : u₁[i] = u[i]'(by omega) := getElem_eq_of_take_eq h1.2 hi1 (by omega) hlt
      have e2 : u₂[i] = u[i]'(by omega) := getElem_eq_of_take_eq h2.2 hi2 (by omega) hlt
      rw [e1, e2]
    · have hi : i = M + 1 := by omega
      subst hi
      dsimp only at heq
      rw [← getLastD_eq_getElem_of_length x hl1, ← getLastD_eq_getElem_of_length x hl2, heq]
  have hcard_le := Finset.card_le_card_of_injOn (fun u' : List V => u'.getLastD x) hmaps hinj
  have hkids_le : (kidsF G (prd a₀ u M) (vtx x u M)).card ≤ d := by
    unfold kidsF
    have hadj' : G.Adj (vtx x u M) (prd a₀ u M) := (rtPre_adj_prd_vtx G hadj hu le_rfl).symm
    rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G _ _).2 hadj'),
      SimpleGraph.card_neighborFinset_eq_degree]
    have := hdeg (vtx x u M); omega
  exact hcard_le.trans hkids_le

private lemma card_extSet_le {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1) {a₀ x : V}
    (hadj : G.Adj a₀ x) {M : ℕ} {u : List V} (hu : u ∈ rtPre G a₀ x M) (j : ℕ) :
    (extSet G a₀ x u j).card ≤ d ^ j := by
  induction j with
  | zero => rw [extSet_zero G hu]; simp
  | succ j ih =>
    have hsum : ((extSet G a₀ x u (j + 1)).card : ℝ) ≤ (d : ℝ) ^ (j + 1) := by
      have e := sum_extSet_split G hu j 1 (fun _ => (1 : ℝ))
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at e
      rw [e]
      calc ∑ w ∈ extSet G a₀ x u j, ((extSet G a₀ x w 1).card : ℝ)
          ≤ ∑ _w ∈ extSet G a₀ x u j, (d : ℝ) := Finset.sum_le_sum fun w hw => by
            exact_mod_cast card_extSet_one_le G hdeg hadj ((mem_extSet_iff G hu).1 hw).1
        _ = ((extSet G a₀ x u j).card : ℝ) * (d : ℝ) := by simp
        _ ≤ (d : ℝ) ^ j * (d : ℝ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast ih) (Nat.cast_nonneg d)
        _ = (d : ℝ) ^ (j + 1) := by rw [pow_succ]
    exact_mod_cast hsum

private lemma card_rtPre_take_eq_le {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1) {a₀ x : V}
    (hadj : G.Adj a₀ x) (a j : ℕ) (hj : j ≤ a) (p : List V) :
    ((rtPre G a₀ x a).filter (fun u => u.take (a - j + 1) = p)).card ≤ d ^ j := by
  by_cases hne : ((rtPre G a₀ x a).filter (fun u => u.take (a - j + 1) = p)).Nonempty
  · obtain ⟨u₀, hu₀⟩ := hne
    rw [Finset.mem_filter] at hu₀
    have hp : p ∈ rtPre G a₀ x (a - j) := hu₀.2 ▸ rtPre_take G hu₀.1 (by omega)
    have hsub : (rtPre G a₀ x a).filter (fun u => u.take (a - j + 1) = p) ⊆
        extSet G a₀ x p j := by
      intro u hu
      rw [Finset.mem_filter] at hu
      rw [mem_extSet_iff G hp, show a - j + j = a by omega]
      exact hu
    exact (Finset.card_le_card hsub).trans (card_extSet_le G hdeg hadj hp j)
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty]
    exact Nat.zero_le _

/-! ### Prefix-determinedness of route quantities -/

private lemma vtx_eq_of_take_eq {x : V} {u₁ u₂ : List V} {t s : ℕ}
    (h : u₁.take (t + 1) = u₂.take (t + 1)) (h1 : t < u₁.length) (h2 : t < u₂.length)
    (hs : s ≤ t) : vtx x u₁ s = vtx x u₂ s := by
  rw [vtx_eq_getElem (by omega), vtx_eq_getElem (by omega)]
  have := congrArg (fun l => l[s]?) h
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega),
    List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at this
  exact Option.some.inj this

private lemma prd_eq_of_take_eq {a₀ : V} {u₁ u₂ : List V} {t s : ℕ}
    (h : u₁.take (t + 1) = u₂.take (t + 1)) (h1 : t < u₁.length) (h2 : t < u₂.length)
    (hs : s ≤ t) : prd a₀ u₁ s = prd a₀ u₂ s := by
  cases s with
  | zero => simp [prd]
  | succ s' =>
    rw [prd_eq_getElem (by omega) (by omega), prd_eq_getElem (by omega) (by omega)]
    have := congrArg (fun l => l[s']?) h
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega),
      List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at this
    exact Option.some.inj this

private lemma retInt_eq_of_take_eq {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {a₀ x : V} {u₁ u₂ : List V} {t k : ℕ}
    (h : u₁.take (t + 1) = u₂.take (t + 1)) (h1 : t < u₁.length) (h2 : t < u₂.length)
    (hk : k ≤ nBat R θ) (ht : batEnd R θ k ≤ t) :
    retInt G R θ a₀ x u₁ k = retInt G R θ a₀ x u₂ k := by
  unfold retInt
  refine Finset.biUnion_congr rfl fun k' hk' => ?_
  rw [Finset.mem_range] at hk'
  have hk'n : k' < nBat R θ := by omega
  have he1 : (batAt R θ k').start + (batAt R θ k').len ≤ t := by
    rw [← batEnd_succ hc0 hR hθ hk'n]
    exact (batEnd_mono hc0 hR hθ (by omega) hk).trans ht
  have he0 : (batAt R θ k').start ≤ t := by omega
  rw [prd_eq_of_take_eq h h1 h2 he0, vtx_eq_of_take_eq h h1 h2 he0,
    prd_eq_of_take_eq h h1 h2 he1, vtx_eq_of_take_eq h h1 h2 he1]

private lemma bInt_eq_of_take_eq {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {a₀ x : V} {u₁ u₂ : List V} {t k : ℕ}
    (h : u₁.take (t + 1) = u₂.take (t + 1)) (h1 : t < u₁.length) (h2 : t < u₂.length)
    (hk : k < nBat R θ) (ht : (batAt R θ k).start ≤ t) :
    bInt G R θ a₀ x u₁ k = bInt G R θ a₀ x u₂ k := by
  unfold bInt
  rw [retInt_eq_of_take_eq G hc0 hR hθ h h1 h2 (by omega) (by rwa [batEnd_lt R θ hk]),
    prd_eq_of_take_eq h h1 h2 ht, vtx_eq_of_take_eq h h1 h2 ht]

private lemma chkAt_iff_of_take_eq {d : ℕ} {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {W : V → ℝ} {O : Finset V} {a₀ x : V}
    {u₁ u₂ : List V} {t k : ℕ} (h : u₁.take (t + 1) = u₂.take (t + 1))
    (h1 : t < u₁.length) (h2 : t < u₂.length) (hk : k < nBat R θ)
    (ht : (batAt R θ k).start ≤ t) :
    chkAt G d c0 W O R θ a₀ x u₁ k ↔ chkAt G d c0 W O R θ a₀ x u₂ k := by
  unfold chkAt chkPre
  have htk : u₁.take ((batAt R θ k).start + 1) = u₂.take ((batAt R θ k).start + 1) := by
    have e1 : (u₁.take (t + 1)).take ((batAt R θ k).start + 1) =
        u₁.take ((batAt R θ k).start + 1) := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    have e2 : (u₂.take (t + 1)).take ((batAt R θ k).start + 1) =
        u₂.take ((batAt R θ k).start + 1) := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    rw [← e1, ← e2, h]
  rw [htk, prd_eq_of_take_eq h h1 h2 ht, vtx_eq_of_take_eq h h1 h2 ht,
    retInt_eq_of_take_eq G hc0 hR hθ h h1 h2 (by omega) (by rwa [batEnd_lt R θ hk])]

private lemma liveAt_iff_of_take_eq {d : ℕ} {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {W : V → ℝ} {O : Finset V} {a₀ x : V}
    {u₁ u₂ : List V} {t k : ℕ} (h : u₁.take (t + 1) = u₂.take (t + 1))
    (h1 : t < u₁.length) (h2 : t < u₂.length) (hk : k < nBat R θ)
    (ht : (batAt R θ k).start ≤ t) :
    liveAt G d c0 W O R θ a₀ x u₁ k ↔ liveAt G d c0 W O R θ a₀ x u₂ k := by
  unfold liveAt
  refine forall₂_congr fun k' hk' => ?_
  have hk'n : k' < nBat R θ := by omega
  have hst : (batAt R θ k').start ≤ t := by
    rw [← batEnd_lt R θ hk'n]
    exact (batEnd_mono hc0 hR hθ hk' (by omega)).trans (by rwa [batEnd_lt R θ hk])
  exact chkAt_iff_of_take_eq G hc0 hR hθ h h1 h2 hk'n hst

private lemma okBef_iff_of_take_eq {d : ℕ} {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {W : V → ℝ} {O : Finset V} {a₀ x : V}
    {u₁ u₂ : List V} {t m : ℕ} (h : u₁.take (t + 1) = u₂.take (t + 1))
    (h1 : t < u₁.length) (h2 : t < u₂.length) (hm : m ≤ nBat R θ)
    (ht : batEnd R θ m ≤ t) :
    okBef G d c0 W O R θ a₀ x u₁ m ↔ okBef G d c0 W O R θ a₀ x u₂ m := by
  unfold okBef
  refine forall₂_congr fun k' hk' => ?_
  have hk'n : k' < nBat R θ := by omega
  have hst : (batAt R θ k').start ≤ t := by
    rw [← batEnd_lt R θ hk'n]
    exact (batEnd_mono hc0 hR hθ (by omega) hm).trans ht
  exact chkAt_iff_of_take_eq G hc0 hR hθ h h1 h2 hk'n hst

private lemma stepF_eq_of_take_eq {d : ℕ} {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {lam : V → ℝ} {a₀ x : V}
    {u₁ u₂ : List V} {t s : ℕ} (h : u₁.take (t + 1) = u₂.take (t + 1))
    (h1 : t < u₁.length) (h2 : t < u₂.length) (hs : s + 1 ≤ t) (hstot : s < totLen θ)
    (σ : V → Bool) :
    stepF G d lam R θ a₀ x u₁ s σ = stepF G d lam R θ a₀ x u₂ s σ := by
  obtain ⟨k', hk', hst1, hst2⟩ := exists_bat_covering hc0 hR hθ le_rfl (by rwa [batEnd_nBat])
  have hbof : batOf R θ s = k' := batOf_eq hc0 hR hθ hk' hst1 hst2
  unfold stepF
  rw [hbof, bInt_eq_of_take_eq G hc0 hR hθ h h1 h2 hk' (by omega),
    prd_eq_of_take_eq h h1 h2 (by omega), vtx_eq_of_take_eq h h1 h2 (by omega),
    vtx_eq_of_take_eq h h1 h2 hs]

private lemma partP_eq_of_take_eq {d : ℕ} {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {lam : V → ℝ} {a₀ x : V}
    {u₁ u₂ : List V} {t t₀ t₁ : ℕ} (h : u₁.take (t + 1) = u₂.take (t + 1))
    (h1 : t < u₁.length) (h2 : t < u₂.length) (ht1 : t₁ ≤ t) (htot : t₁ ≤ totLen θ)
    (σ : V → Bool) :
    partP G d lam R θ a₀ x u₁ t₀ t₁ σ = partP G d lam R θ a₀ x u₂ t₀ t₁ σ := by
  unfold partP
  refine Finset.prod_congr rfl fun s hs => ?_
  rw [Finset.mem_Ico] at hs
  exact stepF_eq_of_take_eq G hc0 hR hθ h h1 h2 (by omega) (by omega) σ

private lemma Jm_eq_of_take_eq {d : ℕ} {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {lam : V → ℝ} {a₀ x : V}
    {u₁ u₂ : List V} {t h_blk : ℕ} (h : u₁.take (t + 1) = u₂.take (t + 1))
    (h1 : t < u₁.length) (h2 : t < u₂.length) (hh : h_blk ≤ K) (ht : blkStart θ h_blk ≤ t)
    (σ : V → Bool) :
    Jm G d lam R θ a₀ x u₁ h_blk σ = Jm G d lam R θ a₀ x u₂ h_blk σ := by
  unfold Jm blkW
  refine Finset.prod_congr rfl fun h' hh' => ?_
  rw [Finset.mem_range] at hh'
  have hle1 : blkStart θ (h' + 1) ≤ blkStart θ h_blk := blkStart_mono θ (by omega)
  have hle2 : blkStart θ (h' + 1) ≤ totLen θ := blkStart_mono θ (by omega)
  rw [partP_eq_of_take_eq G hc0 hR hθ h h1 h2 (hle1.trans ht) hle2 σ]

private lemma multB_eq_of_take_eq {d : ℕ} {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {lam : V → ℝ} {a₀ x : V}
    {u₁ u₂ : List V} {t k : ℕ} (h : u₁.take (t + 1) = u₂.take (t + 1))
    (h1 : t < u₁.length) (h2 : t < u₂.length) (hk : k < nBat R θ)
    (ht : (batAt R θ k).start ≤ t) (σ : V → Bool) :
    multB G d lam R θ a₀ x u₁ k σ = multB G d lam R θ a₀ x u₂ k σ := by
  have hb := batAt_bounds hc0 hR hθ hk
  unfold multB
  have htot : (batAt R θ k).start ≤ totLen θ := by
    rw [← batEnd_lt R θ hk]; exact batEnd_le_totLen hc0 hR hθ (by omega)
  rw [Jm_eq_of_take_eq G hc0 hR hθ h h1 h2 (by omega) (hb.2.2.2.2.2.1.trans ht) σ,
    partP_eq_of_take_eq G hc0 hR hθ h h1 h2 ht htot σ]

private lemma gRef_eq_of_take_eq {d K NB : ℕ} {R : ℕ} {θ : RPar K NB} {x : V}
    {u₁ u₂ : List V} {t s : ℕ} (h : u₁.take (t + 1) = u₂.take (t + 1))
    (h1 : t < u₁.length) (h2 : t < u₂.length) (hs : s ≤ t) (w : V) (σ : V → Bool) :
    gRef d G R θ x u₁ s w σ = gRef d G R θ x u₂ s w σ := by
  unfold gRef; rw [vtx_eq_of_take_eq h h1 h2 hs]

private lemma aRef_eq_of_take_eq {d K NB : ℕ} {R : ℕ} {θ : RPar K NB} {a₀ x : V}
    {u₁ u₂ : List V} {t s : ℕ} (h : u₁.take (t + 1) = u₂.take (t + 1))
    (h1 : t < u₁.length) (h2 : t < u₂.length) (hs : s ≤ t) (σ : V → Bool) :
    aRef d G R θ a₀ x u₁ σ s = aRef d G R θ a₀ x u₂ σ s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    unfold aRef
    rw [ih (by omega), prd_eq_of_take_eq h h1 h2 (by omega),
      vtx_eq_of_take_eq h h1 h2 (by omega), vtx_eq_of_take_eq h h1 h2 hs]
    have hp : prodOne ((kidsF G (prd a₀ u₂ s) (vtx x u₂ s)).erase (vtx x u₂ (s + 1)))
          (fun w => gRef d G R θ x u₁ s w σ) =
        prodOne ((kidsF G (prd a₀ u₂ s) (vtx x u₂ s)).erase (vtx x u₂ (s + 1)))
          (fun w => gRef d G R θ x u₂ s w σ) :=
      Finset.prod_congr rfl fun w _ => by dsimp only; rw [gRef_eq_of_take_eq G h h1 h2 (by omega) w σ]
    rw [hp]

private lemma bRef_eq_of_take_eq {d K NB : ℕ} {R : ℕ} {θ : RPar K NB} {a₀ x : V}
    {u₁ u₂ : List V} {t s : ℕ} (h : u₁.take (t + 1) = u₂.take (t + 1))
    (h1 : t < u₁.length) (h2 : t < u₂.length) (hs : s ≤ t) (σ : V → Bool) :
    bRef d G R θ a₀ x u₁ s σ = bRef d G R θ a₀ x u₂ s σ := by
  unfold bRef
  rw [prd_eq_of_take_eq h h1 h2 hs, vtx_eq_of_take_eq h h1 h2 hs]
  have hp : prodOne (kidsF G (prd a₀ u₂ s) (vtx x u₂ s)) (fun w => gRef d G R θ x u₁ s w σ) =
      prodOne (kidsF G (prd a₀ u₂ s) (vtx x u₂ s)) (fun w => gRef d G R θ x u₂ s w σ) :=
    Finset.prod_congr rfl fun w _ => by dsimp only; rw [gRef_eq_of_take_eq G h h1 h2 hs w σ]
  rw [hp]

private lemma T0Ref_eq_of_take_eq {d K NB : ℕ} {R : ℕ} {θ : RPar K NB} {a₀ x : V}
    {u₁ u₂ : List V} {t s : ℕ} (h : u₁.take (t + 1) = u₂.take (t + 1))
    (h1 : t < u₁.length) (h2 : t < u₂.length) (hs : s + 1 ≤ t) (σ : V → Bool) :
    T0Ref d G R θ a₀ x u₁ s σ = T0Ref d G R θ a₀ x u₂ s σ := by
  unfold T0Ref
  rw [aRef_eq_of_take_eq G h h1 h2 (by omega) σ, prd_eq_of_take_eq h h1 h2 (by omega),
    vtx_eq_of_take_eq h h1 h2 (by omega), vtx_eq_of_take_eq h h1 h2 hs]
  refine congrArg (fun y : ℝ => (1 + aRef d G R θ a₀ x u₂ σ s) * y) ?_
  refine intervalIntegral.integral_congr fun τ _ => ?_
  exact Finset.prod_congr rfl fun w _ => by rw [gRef_eq_of_take_eq G h h1 h2 (by omega) w σ]

/-! ### `routeSeg`, `fwdPaths`, and local [J7] sandwich bound -/

/-- Subpath `[prd t₀, vtx t₀, …, vtx (t₀ + j)]` extracted from `u`. -/
private def routeSeg (a₀ : V) (u : List V) (t₀ j : ℕ) : List V :=
  if t₀ = 0 then a₀ :: u.take (j + 1) else (u.drop (t₀ - 1)).take (j + 2)

private lemma routeSeg_length {a₀ : V} {u : List V} {M t₀ j : ℕ} (hlen : u.length = M + 1)
    (h : t₀ + j ≤ M) : (routeSeg a₀ u t₀ j).length = j + 2 := by
  unfold routeSeg
  split_ifs with ht0
  · simp [Nat.min_eq_left (by omega : j + 1 ≤ u.length)]
  · simp [Nat.min_eq_left (by omega : j + 2 ≤ u.length - (t₀ - 1))]

private lemma routeSeg_getElem {a₀ x : V} {u : List V} {M t₀ j : ℕ} (hlen : u.length = M + 1)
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
      rw [vtx_eq_getElem (by omega)]; congr 1; omega

private lemma routeSeg_mem_fwdPaths {a₀ x : V} (hadj : G.Adj a₀ x) {M : ℕ} {u : List V}
    (hu : u ∈ rtPre G a₀ x M) {t₀ j : ℕ} (h : t₀ + j ≤ M) :
    routeSeg a₀ u t₀ j ∈ SCLarge.fwdPaths G (prd a₀ u t₀) (vtx x u t₀) j := by
  obtain ⟨hh, hnd, hch, hlen, ha0⟩ := rtPre_props G hu
  have hqlen : (routeSeg a₀ u t₀ j).length = j + 2 := routeSeg_length hlen h
  unfold SCLarge.fwdPaths
  rw [Finset.mem_filter, Walks.mem_pfrom]
  refine ⟨⟨?_, ?_, ?_⟩, hqlen, ?_⟩
  · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega : 0 < (routeSeg a₀ u t₀ j).length)]
    congr 1; simpa using routeSeg_getElem (a₀ := a₀) (x := x) hlen h (i := 0) (by omega)
  · unfold routeSeg
    split_ifs with ht0
    · rw [List.nodup_cons]; exact ⟨fun hm => ha0 (List.mem_of_mem_take hm), hnd.take⟩
    · exact hnd.drop.take
  · rw [List.isChain_iff_getElem]
    intro i hi
    have h1 := routeSeg_getElem (a₀ := a₀) (x := x) hlen h (i := i) (by omega)
    have h2 := routeSeg_getElem (a₀ := a₀) (x := x) hlen h (i := i + 1) hi
    rw [h1, h2]; simp only [Nat.succ_ne_zero, ↓reduceIte]
    by_cases hi0 : i = 0
    · subst hi0; simpa using rtPre_adj_prd_vtx G hadj hu (t := t₀) (by omega)
    · rw [if_neg hi0]
      have hsub : t₀ + (i + 1) - 1 = t₀ + i := by omega
      rw [hsub, vtx_eq_getElem (by omega), vtx_eq_getElem (by omega)]
      have hidx : t₀ + i - 1 + 1 = t₀ + i := by omega
      simpa [hidx] using List.isChain_iff_getElem.1 hch (t₀ + i - 1) (by omega)
  · rw [List.getElem?_eq_getElem (by omega : 1 < (routeSeg a₀ u t₀ j).length)]
    congr 1; simpa using routeSeg_getElem (a₀ := a₀) (x := x) hlen h (i := 1) (by omega)

private lemma routeSeg_getLastD {a₀ x : V} {u : List V} {M t₀ j : ℕ} (hlen : u.length = M + 1)
    (h : t₀ + j ≤ M) (dflt : V) :
    (routeSeg a₀ u t₀ j).getLastD dflt = vtx x u (t₀ + j) := by
  have hqlen := routeSeg_length (a₀ := a₀) hlen h
  rw [getLastD_eq_getElem_of_length dflt hqlen]
  simpa using routeSeg_getElem (x := x) hlen h (i := j + 1) (by omega)

private lemma routeSeg_prev {a₀ x : V} {u : List V} {M t₀ j : ℕ} (hlen : u.length = M + 1)
    (h : t₀ + j ≤ M) (dflt : V) :
    (routeSeg a₀ u t₀ j).getD j dflt = prd a₀ u (t₀ + j) := by
  have hqlen := routeSeg_length (a₀ := a₀) hlen h
  rw [List.getD_eq_getElem _ _ (by omega : j < (routeSeg a₀ u t₀ j).length),
    routeSeg_getElem (x := x) hlen h (i := j) (by omega)]
  split_ifs with hj0
  · subst hj0; simp
  · rw [vtx_eq_getElem (by omega), prd_eq_getElem (by omega) (by omega)]

private lemma prd_mem_inc {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {a₀ x : V} (hadj : G.Adj a₀ x)
    {M k' : ℕ} (hk' : k' ≤ nBat R θ) (hM : batEnd R θ k' ≤ M)
    {u : List V} (hu : u ∈ rtPre G a₀ x M) :
    prd a₀ u (batEnd R θ k') ∈ insert a₀ (retInt G R θ a₀ x u k') := by
  cases k' with
  | zero => rw [batEnd_zero hc0 hR hθ]; simp [prd]
  | succ k'' =>
    apply Finset.mem_insert_of_mem
    unfold retInt
    rw [Finset.mem_biUnion]
    refine ⟨k'', Finset.mem_range.2 (Nat.lt_succ_self _), ?_⟩
    rw [Finset.mem_sdiff]
    have hk''n : k'' < nBat R θ := by omega
    have hbnd := batAt_bounds hc0 hR hθ hk''n
    have hstep : (batAt R θ k'').start + (batAt R θ k'').len = batEnd R θ (k'' + 1) :=
      (batEnd_succ hc0 hR hθ hk''n).symm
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
      have hq0 : q[0]'(by omega) = prd a₀ u (batEnd R θ (k'' + 1)) := by
        have := List.head?_eq_getElem? (l := q)
        rw [hqhead, List.getElem?_eq_getElem (by omega : 0 < q.length)] at this
        exact Option.some.inj this.symm
      have hql : q[j + 1]'(by omega) = prd a₀ u (batEnd R θ (k'' + 1)) := by
        rw [getLastD_eq_getElem_of_length _ hqlen] at hqlast; exact hqlast
      have hinj := (List.nodup_iff_injective_getElem.1 hqnd) (a₁ := ⟨j + 1, by omega⟩)
        (a₂ := ⟨0, by omega⟩) (hql.trans hq0.symm)
      simp at hinj

private lemma fwdPath_extend {d D r : ℕ} {O Inc : Finset V} {p₀ v₀ z : V}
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
          have hno := (hchk.2.2 r (by omega) (by omega) q hq).2.2 p₀ hp0
          have hz_eq : z = p₀ := hqi.symm.trans hq0
          exact hno (show G.Adj y p₀ by rwa [← hz_eq])
        · let q2 : List V := q.take (i + 1) ++ [y]
          have hq2_len : q2.length = i + 2 := by
            simp [q2, Nat.min_eq_left (by omega : i + 1 ≤ q.length)]
          have hy_notin : y ∉ q.take (i + 1) := by
            intro hym
            rw [List.mem_iff_getElem] at hym
            obtain ⟨m, hm, hqm⟩ := hym
            rw [List.length_take] at hm; rw [List.getElem_take] at hqm
            have hinj := (List.nodup_iff_injective_getElem.1 hqnd)
              (a₁ := ⟨m, by omega⟩) (a₂ := ⟨r + 1, by omega⟩) (hqm.trans hy_eq.symm)
            simp at hinj; omega
          have hq2_mem : q2 ∈ SCLarge.fwdPaths G p₀ v₀ i := by
            unfold SCLarge.fwdPaths
            rw [Finset.mem_filter, Walks.mem_pfrom]
            refine ⟨⟨?_, ?_, ?_⟩, hq2_len, ?_⟩
            · simp only [q2]
              have hne : q.take (i + 1) ≠ [] := by
                intro hnil; have := congrArg List.length hnil
                rw [List.length_take, Nat.min_eq_left (by omega : i + 1 ≤ q.length),
                  List.length_nil] at this; omega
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
          have hq2_last : q2.getLastD p₀ = q.getLastD p₀ := by simp [q2, hydef]
          have heq := hchk.2.1 i (by omega) r (by omega) q2 hq2_mem q hq hq2_last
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

private lemma fwdPath_kids_card {d D r : ℕ} {O Inc : Finset V} {p₀ v₀ : V}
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

/-- Normalized reference message `(p - x) / (1 - p)` with `p = 1/d`. -/
private def normMsg (d : ℕ) (x : ℝ) : ℝ :=
  ((d : ℝ)⁻¹ - x) / (1 - (d : ℝ)⁻¹)

private lemma sandI_antitone' {d : ℕ} (hd : 2 ≤ d) {h h' : ℕ} (hh : 1 ≤ h) (hle : h ≤ h') :
    SCAng.sandI d h' ⊆ SCAng.sandI d h := by
  induction h' with
  | zero => omega
  | succ m ih =>
    rcases le_or_gt h m with hm | hm
    · exact (SCAng.sand_nested hd (by omega)).trans (ih hm)
    · have : h = m + 1 := by omega
      subst this; exact Set.Subset.rfl

private lemma sandI_mem_unit {d : ℕ} (hd : 2 ≤ d) {h : ℕ} {p : ℝ} (hp : p ∈ SCAng.sandI d h) :
    0 ≤ p ∧ p ≤ 1 := by
  have ha := SCAng.iter_mem hd h
  have hb := SCAng.iter_mem hd (h - 1)
  unfold SCAng.sandI Set.uIcc at hp
  exact ⟨le_trans (le_min ha.1 hb.1) hp.1, le_trans hp.2 (max_le ha.2 hb.2)⟩

private lemma abs_sub_le_of_mem_uIcc {a b x y : ℝ} (hx : x ∈ Set.uIcc a b) (hy : y ∈ Set.uIcc a b) :
    |x - y| ≤ |a - b| := by
  rw [Set.uIcc, Set.mem_Icc] at hx hy
  rw [abs_le]
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab, max_eq_right hab] at hx hy
    rw [abs_of_nonpos (sub_nonpos.2 hab)]; constructor <;> linarith
  · rw [min_eq_right hab, max_eq_left hab] at hx hy
    rw [abs_of_nonneg (sub_nonneg.2 hab)]; constructor <;> linarith

private lemma abs_normMsg_le_of_mem_sandI {d : ℕ} (hd : 2 ≤ d) {Cs : ℝ}
    (hCs : ∀ h : ℕ, 1 ≤ h → |(SCAng.fwd d)^[h] 0 - (SCAng.fwd d)^[h - 1] 0| ≤ Cs / Real.sqrt h)
    {R : ℕ} (hR : 1 ≤ R) {p : ℝ} (hp : p ∈ SCAng.sandI d R) :
    |normMsg d p| ≤ (Cs / (1 - (d : ℝ)⁻¹)) / Real.sqrt R := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hqpos : 0 < 1 - (d : ℝ)⁻¹ := by
    have : (d : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by positivity) hd'
    linarith
  have hfix : (d : ℝ)⁻¹ ∈ SCAng.sandI d R := by
    simpa [one_div] using SCAng.sand_fixed hd hR
  have hsub : |(d : ℝ)⁻¹ - p| ≤ Cs / Real.sqrt R :=
    (abs_sub_le_of_mem_uIcc hfix hp).trans (hCs R hR)
  unfold normMsg
  rw [abs_div, abs_of_pos hqpos, div_le_iff₀ hqpos]
  calc |(d : ℝ)⁻¹ - p| ≤ Cs / Real.sqrt R := hsub
    _ = Cs / (1 - (d : ℝ)⁻¹) / Real.sqrt R * (1 - (d : ℝ)⁻¹) := by
        rw [div_right_comm, div_mul_cancel₀ _ hqpos.ne']

private lemma one_add_normMsg {d : ℕ} (hd : 2 ≤ d) (p : ℝ) :
    1 + normMsg d p = (1 - p) / qd d := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hq : 1 - (d : ℝ)⁻¹ = qd d := by unfold qd; field_simp
  have hq0 : qd d ≠ 0 := (qd_pos hd).ne'
  unfold normMsg; rw [hq]; field_simp [hq0]; unfold qd; field_simp [hd0]; ring

private lemma normMsg_fwdV {d : ℕ} (hd : 2 ≤ d) (p : Fin d → ℝ) (hp : ∀ i, p i ≤ 1) :
    (1 - ∏ i, (1 + normMsg d (p i))) / ((d : ℝ) - 1 + ∏ i, (1 + normMsg d (p i))) =
      normMsg d (SCAng.fwdV (lamc d) p) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
  have hq0 : qd d ≠ 0 := (qd_pos hd).ne'
  have hlpos : 0 < lamc d := lamc_pos hd
  have hkey : lamc d * qd d ^ d = 1 / ((d : ℝ) - 1) := lamc_mul_qd_pow hd
  set P : ℝ := ∏ i : Fin d, (1 - p i)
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
  field_simp [hd0, hd1, h1X, hden, h1d]; ring

private lemma fwdV_mem_sandI {d : ℕ} (hd : 2 ≤ d) {R : ℕ} (hR : 1 ≤ R) {p : Fin d → ℝ}
    (hp : ∀ i, p i ∈ SCAng.sandI d R) :
    SCAng.fwdV (lamc d) p ∈ SCAng.sandI d R := by
  have hmem := SCAng.fwdV_mem_uIcc hd (SCAng.iter_mem hd R) (SCAng.iter_mem hd (R - 1)) hp
  rw [SCAng.iter_succ' R, SCAng.iter_succ' (R - 1), Nat.sub_add_cancel hR] at hmem
  exact SCAng.sand_nested hd hR hmem

private lemma finset_step_mem_sandI {d R : ℕ} (hd : 2 ≤ d) (hR : 1 ≤ R)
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

private def stepFwdPath (d : ℕ) (p₀ : V) (q : List V) (i : Fin d) : List V :=
  let N := (G.neighborFinset (q.getLastD p₀)).erase (q.getD (q.length - 2) p₀)
  if hc : N.card = d then q ++ [((N.equivFinOfCardEq hc).symm i).1] else q

private lemma fwdOcc_mem_sandI {d D r₀ h : ℕ} (hd : 2 ≤ d) (hh : 1 ≤ h) (hrh : r₀ + h ≤ D)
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
      have hq := ih (by omega)
      have hqlen : (walkP γ).length = r₀ + γ.length + 2 := (Finset.mem_filter.1 hq).2.1
      have hlt : r₀ + γ.length < D := by omega
      have hcard : ((G.neighborFinset ((walkP γ).getLastD p₀)).erase
          ((walkP γ).getD ((walkP γ).length - 2) p₀)).card = d := by
        rw [hqlen, show r₀ + γ.length + 2 - 2 = r₀ + γ.length by omega]
        exact fwdPath_kids_card G hchk hq hlt
      rw [hwalk_append]; unfold stepFwdPath; rw [dif_pos hcard]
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
        unfold stepFwdPath; rw [dif_pos hcard]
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
    · intro γ hγ; dsimp only [occTree]
      rw [hγ, Nat.sub_self, SCLarge.fwdOcc]; unfold SCPositive.spinR; split_ifs <;> norm_num
    · intro γ hγ; dsimp only [occTree]
      rw [hγ, Nat.sub_self, SCLarge.fwdOcc]; unfold SCPositive.spinR; split_ifs <;> norm_num
  have hroot := SCAng.sand_mem hd hh htree
  have hq0len : q₀.length = r₀ + 2 := (Finset.mem_filter.1 hq₀).2.1
  simpa [occTree, walkP, hq0len] using hroot

/-- Reference messages lie in `normMsg '' SCAng.sandI d R` on any prefix through batch `k`. -/
private lemma ref_mem_sandI {d : ℕ} (hd : 2 ≤ d) {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {O : Finset V} {W : V → ℝ} {a₀ x : V} (hadj : G.Adj a₀ x)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {k M : ℕ} (hk : k < nBat R θ) (hM1 : (batAt R θ k).start ≤ M)
    (hM2 : M ≤ (batAt R θ k).start + (batAt R θ k).len)
    {u : List V} (hu : u ∈ rtPre G a₀ x M) (hlive : liveAt G d c0 W O R θ a₀ x u k)
    (σ : V → Bool) :
    (∀ t ≤ M, t < (batAt R θ k).start + (batAt R θ k).len →
      (kidsF G (prd a₀ u t) (vtx x u t)).card = d ∧
      ∀ w ∈ kidsF G (prd a₀ u t) (vtx x u t),
        ∃ p ∈ SCAng.sandI d R, gRef d G R θ x u t w σ = normMsg d p) ∧
    (∀ t ≤ M, ∃ pa ∈ SCAng.sandI d R, aRef d G R θ a₀ x u σ t = normMsg d pa) := by
  obtain ⟨_, _, _, hulen, _⟩ := rtPre_props G hu
  have hstep_info : ∀ t ≤ M, t < (batAt R θ k).start + (batAt R θ k).len →
      (kidsF G (prd a₀ u t) (vtx x u t)).card = d ∧
      ∀ w ∈ kidsF G (prd a₀ u t) (vtx x u t),
        ∃ p ∈ SCAng.sandI d R, gRef d G R θ x u t w σ = normMsg d p := by
    intro t htM ht_lt
    have ht_end : t < batEnd R θ (k + 1) := by rwa [batEnd_succ hc0 hR hθ hk]
    obtain ⟨k', hk'lt, ht1, ht2⟩ := exists_bat_covering hc0 hR hθ (by omega) ht_end
    have hk'k : k' ≤ k := by omega
    have hk'n : k' < nBat R θ := by omega
    have hbof : batOf R θ t = k' := batOf_eq hc0 hR hθ hk'n ht1 ht2
    have hchk : chkFwd G d O (insert a₀ (retInt G R θ a₀ x u k'))
        (prd a₀ u (batAt R θ k').start) (vtx x u (batAt R θ k').start) (3 * R) :=
      (hlive k' hk'k).2.2
    have hp0 : prd a₀ u (batAt R θ k').start ∈ insert a₀ (retInt G R θ a₀ x u k') := by
      rw [← batEnd_lt R θ hk'n]
      exact prd_mem_inc G hc0 hR hθ hadj (by omega)
        (by rw [batEnd_lt R θ hk'n]; omega) hu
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
      unfold kidsF; rw [← hqt_last, ← hqt_prev]; exact fwdPath_kids_card G hchk hqt hjlt
    refine ⟨hcard, fun w hw => ?_⟩
    set dep := (batAt R θ k').dep - j - 1
    have hdep_ge : R ≤ dep := by omega
    have hdep_pos : 1 ≤ dep := by omega
    have hsum_le : (j + 1) + dep ≤ 3 * R := by omega
    have hw' : w ∈ (G.neighborFinset ((routeSeg a₀ u t₀ j).getLastD (prd a₀ u t₀))).erase
        ((routeSeg a₀ u t₀ j).getD j (prd a₀ u t₀)) := by rwa [hqt_last, hqt_prev]
    have hqw : routeSeg a₀ u t₀ j ++ [w] ∈
        SCLarge.fwdPaths G (prd a₀ u t₀) (vtx x u t₀) (j + 1) :=
      fwdPath_extend G hchk hp0 hqt hjlt hw'
    have hocc_mem := fwdOcc_mem_sandI G hd hdep_pos hsum_le hchk hp0 hqw σ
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
  have ha_mem : ∀ t ≤ M, ∃ pa ∈ SCAng.sandI d R, aRef d G R θ a₀ x u σ t = normMsg d pa := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨(d : ℝ)⁻¹, by simpa [one_div] using SCAng.sand_fixed hd hR, ?_⟩
      simp [aRef, normMsg]
    | succ t ih =>
      intro ht
      obtain ⟨pa, hpa, ha_eq⟩ := ih (by omega)
      obtain ⟨hcard, hg⟩ := hstep_info t (by omega) (by omega)
      have hvmem : vtx x u (t + 1) ∈ kidsF G (prd a₀ u t) (vtx x u t) :=
        rtPre_next_mem_kidsF G hu (by omega)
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
        · exact Finset.prod_congr rfl fun w hw => by
            simp [p', Function.update_of_ne (Finset.ne_of_mem_erase hw),
              hp_eq w (Finset.mem_of_mem_erase hw)]
      refine ⟨q, hq, ?_⟩
      change (1 - (1 + aRef d G R θ a₀ x u σ t) *
            prodOne (S.erase v) (fun w => gRef d G R θ x u t w σ)) /
          ((d : ℝ) - 1 + (1 + aRef d G R θ a₀ x u σ t) *
            prodOne (S.erase v) (fun w => gRef d G R θ x u t w σ)) = normMsg d q
      rw [hprod_eq]; exact hq_eq
  exact ⟨hstep_info, ha_mem⟩

end routes

/-! ## Section 4: `b`-th moment bounds on reference and actual products via [J8] and [J9] -/

section moments

open Classical

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma T0D_pos {d : ℕ} {a : ℝ} {g : Fin d → ℝ}
    (ha : |a| ≤ 1 / 2) (hg : ∀ w, |g w| ≤ 1 / 2) (v : Fin d) :
    0 < T0D d a g v := by
  unfold T0D
  have ha1 : 1 / 2 ≤ 1 + a := by linarith [(abs_le.1 ha).1]
  set S' := (Finset.univ : Finset (Fin d)).erase v
  have hcont : Continuous (fun t : ℝ => ∏ w ∈ S', (1 + t * g w)) :=
    continuous_finsetProd S' fun w _ => continuous_const.add (continuous_id.mul continuous_const)
  have hge : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 / 2 : ℝ) ^ S'.card ≤ ∏ w ∈ S', (1 + t * g w) := by
    intro t ht
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun w _ => ?_
    have hgw := (abs_le.1 (hg w)).1
    nlinarith [ht.1, ht.2]
  have hint : (1 / 2 : ℝ) ^ S'.card ≤ ∫ t in (0 : ℝ)..1, ∏ w ∈ S', (1 + t * g w) := by
    have h := intervalIntegral.integral_mono_on (a := 0) (b := 1) (μ := MeasureTheory.volume)
      zero_le_one intervalIntegrable_const (hcont.intervalIntegrable 0 1) hge
    simpa using h
  have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ S'.card := by positivity
  exact mul_pos (by linarith) (lt_of_lt_of_le hpow hint)

private lemma T0Ref_pos {d K NB R : ℕ} {θ : RPar K NB} {a₀ x : V} {u : List V} {s : ℕ}
    {σ : V → Bool}
    (ha : |aRef d G R θ a₀ x u σ s| ≤ 1 / 2)
    (hg : ∀ w ∈ (kidsF G (prd a₀ u s) (vtx x u s)).erase (vtx x u (s + 1)),
      |gRef d G R θ x u s w σ| ≤ 1 / 2) :
    0 < T0Ref d G R θ a₀ x u s σ := by
  unfold T0Ref
  have ha1 : 1 / 2 ≤ 1 + aRef d G R θ a₀ x u σ s := by linarith [(abs_le.1 ha).1]
  set S' := (kidsF G (prd a₀ u s) (vtx x u s)).erase (vtx x u (s + 1))
  have hcont : Continuous (fun t : ℝ => ∏ w ∈ S', (1 + t * gRef d G R θ x u s w σ)) :=
    continuous_finsetProd S' fun w _ => continuous_const.add (continuous_id.mul continuous_const)
  have hge : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 / 2 : ℝ) ^ S'.card ≤ ∏ w ∈ S', (1 + t * gRef d G R θ x u s w σ) := by
    intro t ht
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun w hw => ?_
    have hgw := (abs_le.1 (hg w hw)).1
    nlinarith [ht.1, ht.2]
  have hint : (1 / 2 : ℝ) ^ S'.card ≤
      ∫ t in (0 : ℝ)..1, ∏ w ∈ S', (1 + t * gRef d G R θ x u s w σ) := by
    have h := intervalIntegral.integral_mono_on (a := 0) (b := 1) (μ := MeasureTheory.volume)
      zero_le_one intervalIntegrable_const (hcont.intervalIntegrable 0 1) hge
    simpa using h
  have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ S'.card := by positivity
  exact mul_pos (by linarith) (lt_of_lt_of_le hpow hint)

private lemma bRef_succ_eq_gRef {d : ℕ} (hd : 2 ≤ d) {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0)
    (hR : 1 ≤ R) {O : Finset V} {W : V → ℝ} {a₀ x : V} (hadj : G.Adj a₀ x)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {k j : ℕ} (hk : k < nBat R θ)
    (hj1 : j + 1 < (batAt R θ k).len)
    {u : List V} (hu : u ∈ rtPre G a₀ x ((batAt R θ k).start + j + 1))
    (hlive : liveAt G d c0 W O R θ a₀ x u k) (σ : V → Bool) :
    bRef d G R θ a₀ x u ((batAt R θ k).start + j + 1) σ =
      gRef d G R θ x u ((batAt R θ k).start + j) (vtx x u ((batAt R θ k).start + j + 1)) σ := by
  set tk := (batAt R θ k).start
  have hkb := batAt_bounds hc0 hR hθ hk
  have hulen := (rtPre_props G hu).2.2.2.1
  have hbo0 : batOf R θ (tk + j) = k := batOf_eq hc0 hR hθ hk (by omega) (by omega)
  have hbo1 : batOf R θ (tk + j + 1) = k := batOf_eq hc0 hR hθ hk (by omega) (by omega)
  have hprd : prd a₀ u (tk + j + 1) = vtx x u (tk + j) := by
    rw [prd_eq_getElem (by omega) (by omega), vtx_eq_getElem (by omega)]; congr 1
  obtain ⟨hstep, _⟩ := ref_mem_sandI G hd hc0 hR hadj hθ hk (by omega) (by omega) hu hlive σ
  obtain ⟨hcard, hg_all⟩ := hstep (tk + j + 1) le_rfl (by omega)
  set S := kidsF G (prd a₀ u (tk + j + 1)) (vtx x u (tk + j + 1))
  set dep := (batAt R θ k).dep - (j + 1) - 1
  have hdep_succ : (batAt R θ k).dep - j - 1 = dep + 1 := by omega
  let e : Fin d ≃ {w // w ∈ S} := (S.equivFinOfCardEq hcard).symm
  let pf : Fin d → ℝ := fun i => SCLarge.fwdOcc G d σ dep (vtx x u (tk + j + 1)) (e i).1
  have hpf_eq : ∀ i : Fin d, gRef d G R θ x u (tk + j + 1) (e i).1 σ = normMsg d (pf i) := by
    intro i
    unfold gRef normMsg
    rw [hbo1, show tk + j + 1 - tk = j + 1 by omega]
  have hpf_le : ∀ i : Fin d, pf i ≤ 1 := by
    intro i
    obtain ⟨p, hp, hpeq⟩ := hg_all (e i).1 (e i).2
    have hnorm : normMsg d (pf i) = normMsg d p := (hpf_eq i).symm.trans hpeq
    have hqpos : 0 < 1 - (d : ℝ)⁻¹ := by
      have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
      have : (d : ℝ)⁻¹ ≤ 1 / 2 := by
        rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by positivity) hd'
      linarith
    have hpe : pf i = p := by
      unfold normMsg at hnorm
      have := (div_left_inj' hqpos.ne').1 hnorm
      linarith
    rw [hpe]; exact (sandI_mem_unit hd hp).2
  have hprod : prodOne S (fun w => gRef d G R θ x u (tk + j + 1) w σ) =
      ∏ i : Fin d, (1 + normMsg d (pf i)) := by
    unfold prodOne
    rw [← Finset.prod_coe_sort S (fun w => 1 + gRef d G R θ x u (tk + j + 1) w σ)]
    rw [← Equiv.prod_comp e (fun w : {w // w ∈ S} => 1 + gRef d G R θ x u (tk + j + 1) w.1 σ)]
    exact Finset.prod_congr rfl fun i _ => by rw [hpf_eq i]
  have hfwdV_eq : SCAng.fwdV (lamc d) pf =
      SCLarge.fwdOcc G d σ (dep + 1) (vtx x u (tk + j)) (vtx x u (tk + j + 1)) := by
    unfold SCAng.fwdV SCLarge.fwdOcc
    have hS : (G.neighborFinset (vtx x u (tk + j + 1))).erase (vtx x u (tk + j)) = S := by
      unfold S kidsF; rw [hprd]
    rw [hS]
    have hprod2 : ∏ i : Fin d, (1 - pf i) =
        ∏ w ∈ S, (1 - SCLarge.fwdOcc G d σ dep (vtx x u (tk + j + 1)) w) := by
      rw [← Finset.prod_coe_sort S (fun w => 1 - SCLarge.fwdOcc G d σ dep (vtx x u (tk + j + 1)) w)]
      exact Equiv.prod_comp e (fun w : {w // w ∈ S} =>
        1 - SCLarge.fwdOcc G d σ dep (vtx x u (tk + j + 1)) w.1)
    rw [hprod2]
  unfold bRef
  change (1 - prodOne S (fun w => gRef d G R θ x u (tk + j + 1) w σ)) /
      ((d : ℝ) - 1 + prodOne S (fun w => gRef d G R θ x u (tk + j + 1) w σ)) = _
  rw [hprod, normMsg_fwdV hd pf hpf_le, hfwdV_eq]
  unfold gRef normMsg
  rw [hbo0, show tk + j - tk = j by omega, hdep_succ]

/-- Matching one-step extensions `u₁ ∈ extSet u_j 1` to `Fin d` slots for `T0D` and `aNextD`. -/
private lemma one_step_match {d K NB R : ℕ} {θ : RPar K NB} {a₀ x : V} {M : ℕ}
    {u_j : List V} (hu_j_r : u_j ∈ rtPre G a₀ x M)
    (hcard_j : (kidsF G (prd a₀ u_j M) (vtx x u_j M)).card = d) (σ : V → Bool)
    {u₁ : List V} (hu₁ : u₁ ∈ extSet G a₀ x u_j 1) :
    let S := kidsF G (prd a₀ u_j M) (vtx x u_j M)
    let e := (S.equivFinOfCardEq hcard_j).symm
    let aVal := aRef d G R θ a₀ x u_j σ M
    let gFin : Fin d → ℝ := fun i => gRef d G R θ x u_j M (e i).1 σ
    ∃ i : Fin d, (e i).1 = vtx x u₁ (M + 1) ∧
      T0Ref d G R θ a₀ x u₁ M σ = T0D d aVal gFin i ∧
      aRef d G R θ a₀ x u₁ σ (M + 1) = aNextD d aVal gFin i := by
  intro S e aVal gFin
  have hlj := (rtPre_props G hu_j_r).2.2.2.1
  have hu1_r : u₁ ∈ rtPre G a₀ x (M + 1) := ((mem_extSet_iff G hu_j_r).1 hu₁).1
  have hl1 := (rtPre_props G hu1_r).2.2.2.1
  have htake_u1 : u₁.take (M + 1) = u_j.take (M + 1) := by
    rw [((mem_extSet_iff G hu_j_r).1 hu₁).2, List.take_of_length_le (by omega)]
  have hv_mem : vtx x u₁ (M + 1) ∈ S := by
    have := rtPre_next_mem_kidsF G hu1_r (t := M) (by omega)
    rwa [prd_eq_of_take_eq htake_u1 (by omega) (by omega) le_rfl,
      vtx_eq_of_take_eq htake_u1 (by omega) (by omega) le_rfl] at this
  let i0 : Fin d := (S.equivFinOfCardEq hcard_j) ⟨vtx x u₁ (M + 1), hv_mem⟩
  have hei0 : (e i0).1 = vtx x u₁ (M + 1) := by simp [e, i0]
  refine ⟨i0, hei0, ?_, ?_⟩
  · unfold T0Ref T0D
    rw [aRef_eq_of_take_eq G htake_u1 (by omega) (by omega) le_rfl σ,
      prd_eq_of_take_eq htake_u1 (by omega) (by omega) le_rfl,
      vtx_eq_of_take_eq htake_u1 (by omega) (by omega) le_rfl]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    refine Finset.prod_bij
      (fun w hw => (S.equivFinOfCardEq hcard_j) ⟨w, (Finset.mem_erase.1 hw).2⟩)
      ?_ ?_ ?_ ?_
    · intro w hw
      rw [Finset.mem_erase]
      refine ⟨fun heq => (Finset.mem_erase.1 hw).1
        (congrArg Subtype.val ((S.equivFinOfCardEq hcard_j).injective heq)), Finset.mem_univ _⟩
    · intro w₁ hw₁ w₂ hw₂ heq
      exact congrArg Subtype.val ((S.equivFinOfCardEq hcard_j).injective heq)
    · intro i hi
      rw [Finset.mem_erase] at hi
      refine ⟨(e i).1, Finset.mem_erase.2 ⟨fun heq => hi.1 ?_, (e i).2⟩, by simp [e]⟩
      exact e.injective (Subtype.ext (heq.trans hei0.symm))
    · intro w hw
      simp only [gFin, e, Equiv.symm_apply_apply]
      rw [gRef_eq_of_take_eq G htake_u1 (by omega) (by omega) le_rfl w σ]
  · unfold aRef aNextD Fd prodOne
    rw [aRef_eq_of_take_eq G htake_u1 (by omega) (by omega) le_rfl σ,
      prd_eq_of_take_eq htake_u1 (by omega) (by omega) le_rfl,
      vtx_eq_of_take_eq htake_u1 (by omega) (by omega) le_rfl]
    have hprod : (1 + aVal) * ∏ w ∈ S.erase (vtx x u₁ (M + 1)),
        (1 + gRef d G R θ x u₁ M w σ) =
        ∏ i : Fin d, (1 + Function.update gFin i0 aVal i) := by
      rw [← Finset.mul_prod_erase univ (fun i => 1 + Function.update gFin i0 aVal i)
        (Finset.mem_univ i0)]
      simp only [Function.update_self]
      congr 1
      refine Finset.prod_bij
        (fun w hw => (S.equivFinOfCardEq hcard_j) ⟨w, (Finset.mem_erase.1 hw).2⟩)
        ?_ ?_ ?_ ?_
      · intro w hw
        rw [Finset.mem_erase]
        refine ⟨fun heq => (Finset.mem_erase.1 hw).1
          (congrArg Subtype.val ((S.equivFinOfCardEq hcard_j).injective heq)), Finset.mem_univ _⟩
      · intro w₁ hw₁ w₂ hw₂ heq
        exact congrArg Subtype.val ((S.equivFinOfCardEq hcard_j).injective heq)
      · intro i hi
        rw [Finset.mem_erase] at hi
        refine ⟨(e i).1, Finset.mem_erase.2 ⟨fun heq => hi.1 ?_, (e i).2⟩, by simp [e]⟩
        exact e.injective (Subtype.ext (heq.trans hei0.symm))
      · intro w hw
        have hne : (S.equivFinOfCardEq hcard_j) ⟨w, (Finset.mem_erase.1 hw).2⟩ ≠ i0 := by
          intro heq
          exact (Finset.mem_erase.1 hw).1
            (congrArg Subtype.val ((S.equivFinOfCardEq hcard_j).injective heq))
        rw [Function.update_of_ne hne]
        simp only [gFin, e, Equiv.symm_apply_apply]
        rw [gRef_eq_of_take_eq G htake_u1 (by omega) (by omega) le_rfl w σ]
    rw [hprod]

/-- One-step inequality for `T0Ref ^ b * Hm` from [J9] at exponent `b > 0`. -/
private lemma one_step_rpow_bound {d : ℕ} (hd : 2 ≤ d)
    {b δ₀ C9 Cs : ℝ} (hb : 0 < b) (hC9 : 0 ≤ C9) (hCs0 : 0 ≤ Cs)
    (hCs : ∀ h : ℕ, 1 ≤ h → |(SCAng.fwd d)^[h] 0 - (SCAng.fwd d)^[h - 1] 0| ≤ Cs / Real.sqrt h)
    (hJ9_b : ∀ (a : ℝ) (g : Fin d → ℝ), |a| ≤ δ₀ → (∀ w, |g w| ≤ δ₀) →
      |(d : ℝ)⁻¹ * ∑ v, T0D d a g v ^ b * Hm d b (aNextD d a g v) (g v) -
        Hm d b a (Fd d g)| ≤ C9 * (a ^ 2 + ∑ w, g w ^ 2))
    {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    (hR_small : (Cs / (1 - (d : ℝ)⁻¹)) / Real.sqrt R ≤ min δ₀ (1 / 2))
    (hR_H : b * (|alphaJ d| + |betaJ d|) * ((Cs / (1 - (d : ℝ)⁻¹)) / Real.sqrt R) ≤ 1 / 2)
    {W : V → ℝ} {O : Finset V} {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {a₀ x : V} (hadj : G.Adj a₀ x) {k j : ℕ} (hk : k < nBat R θ) (hj : j < (batAt R θ k).len)
    {u_j : List V} (hu_j_r : u_j ∈ rtPre G a₀ x ((batAt R θ k).start + j))
    (hlive_uj : liveAt G d c0 W O R θ a₀ x u_j k) (σ : V → Bool) :
    ∑ u₁ ∈ extSet G a₀ x u_j 1, (d : ℝ)⁻¹ * T0Ref d G R θ a₀ x u₁ ((batAt R θ k).start + j) σ ^ b *
        Hm d b (aRef d G R θ a₀ x u₁ σ ((batAt R θ k).start + j + 1))
          (gRef d G R θ x u_j ((batAt R θ k).start + j) (vtx x u₁ ((batAt R θ k).start + j + 1)) σ) ≤
      (1 + (2 * C9 * ((d : ℝ) + 1) * (Cs / (1 - (d : ℝ)⁻¹)) ^ 2) / (R : ℝ)) *
        Hm d b (aRef d G R θ a₀ x u_j σ ((batAt R θ k).start + j))
          (bRef d G R θ a₀ x u_j ((batAt R θ k).start + j) σ) := by
  set tk := (batAt R θ k).start
  set C7 : ℝ := Cs / (1 - (d : ℝ)⁻¹) with hC7def
  set Cstep : ℝ := 2 * C9 * ((d : ℝ) + 1) * C7 ^ 2 with hCstepdef
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hlj := (rtPre_props G hu_j_r).2.2.2.1
  have hHm_lo_fn : ∀ a b' : ℝ, |a| ≤ C7 / Real.sqrt R → |b'| ≤ C7 / Real.sqrt R →
      1 / 2 ≤ Hm d b a b' := by
    intro a b' ha hb'
    unfold Hm
    have hdiff : |b * (alphaJ d * a + betaJ d * b')| ≤ 1 / 2 := by
      calc |b * (alphaJ d * a + betaJ d * b')|
          = b * |alphaJ d * a + betaJ d * b'| := by rw [abs_mul, abs_of_pos hb]
        _ ≤ b * (|alphaJ d| * |a| + |betaJ d| * |b'|) := by
            gcongr; exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
        _ ≤ b * (|alphaJ d| * (C7 / Real.sqrt R) + |betaJ d| * (C7 / Real.sqrt R)) := by gcongr
        _ = b * (|alphaJ d| + |betaJ d|) * (C7 / Real.sqrt R) := by ring
        _ ≤ 1 / 2 := hR_H
    linarith [(abs_le.1 hdiff).1]
  obtain ⟨hstep_j, ha_j⟩ := ref_mem_sandI G hd hc0 hR hadj hθ hk (by omega) (by omega)
    hu_j_r hlive_uj σ
  obtain ⟨pa, hpa_mem, hpa_eq⟩ := ha_j (tk + j) le_rfl
  obtain ⟨hcard_j, hg_j⟩ := hstep_j (tk + j) le_rfl (by omega)
  set S := kidsF G (prd a₀ u_j (tk + j)) (vtx x u_j (tk + j))
  let e := (S.equivFinOfCardEq hcard_j).symm
  set aVal : ℝ := aRef d G R θ a₀ x u_j σ (tk + j)
  let gFin : Fin d → ℝ := fun i => gRef d G R θ x u_j (tk + j) (e i).1 σ
  have ha_bd : |aVal| ≤ C7 / Real.sqrt R := by
    rw [show aVal = normMsg d pa from hpa_eq]
    exact abs_normMsg_le_of_mem_sandI hd hCs hR hpa_mem
  have hg_bd : ∀ i : Fin d, |gFin i| ≤ C7 / Real.sqrt R := fun i => by
    obtain ⟨pg, hpg_mem, hpg_eq⟩ := hg_j (e i).1 (e i).2
    rw [show gFin i = normMsg d pg from hpg_eq]
    exact abs_normMsg_le_of_mem_sandI hd hCs hR hpg_mem
  have hFd_eq : Fd d gFin = bRef d G R θ a₀ x u_j (tk + j) σ := by
    unfold Fd bRef prodOne
    have hp : ∏ i : Fin d, (1 + gFin i) =
        ∏ w ∈ S, (1 + gRef d G R θ x u_j (tk + j) w σ) := by
      rw [← Finset.prod_coe_sort S (fun w => 1 + gRef d G R θ x u_j (tk + j) w σ)]
      exact Equiv.prod_comp e (fun w : {w // w ∈ S} => 1 + gRef d G R θ x u_j (tk + j) w.1 σ)
    rw [hp]
  have hb_bd : |Fd d gFin| ≤ C7 / Real.sqrt R := by
    have hpf : ∀ i : Fin d, ∃ p ∈ SCAng.sandI d R, gFin i = normMsg d p :=
      fun i => hg_j (e i).1 (e i).2
    choose pf hpf_mem hpf_eq using hpf
    have h1 : Fd d gFin = normMsg d (SCAng.fwdV (lamc d) pf) := by
      unfold Fd; simp_rw [hpf_eq]
      exact normMsg_fwdV hd pf fun i => (sandI_mem_unit hd (hpf_mem i)).2
    rw [h1]
    exact abs_normMsg_le_of_mem_sandI hd hCs hR (fwdV_mem_sandI hd hR hpf_mem)
  have hmatch : ∀ u₁ ∈ extSet G a₀ x u_j 1,
      ∃ i : Fin d, (e i).1 = vtx x u₁ (tk + j + 1) ∧
        T0Ref d G R θ a₀ x u₁ (tk + j) σ = T0D d aVal gFin i ∧
        aRef d G R θ a₀ x u₁ σ (tk + j + 1) = aNextD d aVal gFin i :=
    fun u₁ hu₁ => one_step_match G hu_j_r hcard_j σ hu₁
  have hterm_nn : ∀ i : Fin d,
      0 ≤ T0D d aVal gFin i ^ b * Hm d b (aNextD d aVal gFin i) (gFin i) := fun i => by
    have hpf : ∀ r : Fin d, ∃ p ∈ SCAng.sandI d R, Function.update gFin i aVal r = normMsg d p := by
      intro r
      by_cases hr : r = i
      · subst hr; simp only [Function.update_self]; exact ⟨pa, hpa_mem, hpa_eq⟩
      · rw [Function.update_of_ne hr]; exact hg_j (e r).1 (e r).2
    choose pf hpf_mem hpf_eq using hpf
    have ha_next_bd : |aNextD d aVal gFin i| ≤ C7 / Real.sqrt R := by
      have : aNextD d aVal gFin i = normMsg d (SCAng.fwdV (lamc d) pf) := by
        unfold aNextD Fd; simp_rw [hpf_eq]
        exact normMsg_fwdV hd pf fun r => (sandI_mem_unit hd (hpf_mem r)).2
      rw [this]
      exact abs_normMsg_le_of_mem_sandI hd hCs hR (fwdV_mem_sandI hd hR hpf_mem)
    have hHm_lo := hHm_lo_fn _ _ ha_next_bd (hg_bd i)
    have hTpos := T0D_pos (ha_bd.trans (hR_small.trans (min_le_right _ _)))
      (fun r => (hg_bd r).trans (hR_small.trans (min_le_right _ _))) i
    exact mul_nonneg (Real.rpow_pos_of_pos hTpos b).le (by linarith)
  let f : List V → Fin d := fun u₁ =>
    if h : vtx x u₁ (tk + j + 1) ∈ S then (S.equivFinOfCardEq hcard_j) ⟨_, h⟩
    else ⟨0, by omega⟩
  have hf_inj : Set.InjOn f (extSet G a₀ x u_j 1 : Set (List V)) := by
    intro u₁ h1 u₂ h2 heq
    obtain ⟨i₁, hi₁, _, _⟩ := hmatch u₁ h1
    obtain ⟨i₂, hi₂, _, _⟩ := hmatch u₂ h2
    have hmem1 : vtx x u₁ (tk + j + 1) ∈ S := by rw [← hi₁]; exact (e i₁).2
    have hmem2 : vtx x u₂ (tk + j + 1) ∈ S := by rw [← hi₂]; exact (e i₂).2
    simp only [f, dif_pos hmem1, dif_pos hmem2] at heq
    have hv_eq : vtx x u₁ (tk + j + 1) = vtx x u₂ (tk + j + 1) :=
      congrArg Subtype.val ((S.equivFinOfCardEq hcard_j).injective heq)
    have h1' := (mem_extSet_iff G hu_j_r).1 h1
    have h2' := (mem_extSet_iff G hu_j_r).1 h2
    have hl1 := (rtPre_props G h1'.1).2.2.2.1
    have hl2 := (rtPre_props G h2'.1).2.2.2.1
    apply List.ext_getElem (by omega)
    intro r hr1 hr2
    by_cases hlt : r < tk + j + 1
    · have e1 : u₁[r] = u_j[r]'(by omega) := getElem_eq_of_take_eq h1'.2 hr1 (by omega) hlt
      have e2 : u₂[r] = u_j[r]'(by omega) := getElem_eq_of_take_eq h2'.2 hr2 (by omega) hlt
      rw [e1, e2]
    · have hr : r = tk + j + 1 := by omega
      subst hr
      rw [← vtx_eq_getElem (x := x) hr1, ← vtx_eq_getElem (x := x) hr2, hv_eq]
  let phi : Fin d → ℝ := fun i =>
    (d : ℝ)⁻¹ * (T0D d aVal gFin i ^ b * Hm d b (aNextD d aVal gFin i) (gFin i))
  have hsum_le : ∑ u₁ ∈ extSet G a₀ x u_j 1, (d : ℝ)⁻¹ * T0Ref d G R θ a₀ x u₁ (tk + j) σ ^ b *
        Hm d b (aRef d G R θ a₀ x u₁ σ (tk + j + 1))
          (gRef d G R θ x u_j (tk + j) (vtx x u₁ (tk + j + 1)) σ) ≤
      (d : ℝ)⁻¹ * ∑ i : Fin d, T0D d aVal gFin i ^ b * Hm d b (aNextD d aVal gFin i) (gFin i) := by
    rw [Finset.mul_sum]
    calc ∑ u₁ ∈ extSet G a₀ x u_j 1, _
        = ∑ u₁ ∈ extSet G a₀ x u_j 1, phi (f u₁) := by
          refine Finset.sum_congr rfl fun u₁ hu₁ => ?_
          obtain ⟨i, hei, hT, hA⟩ := hmatch u₁ hu₁
          have hmem : vtx x u₁ (tk + j + 1) ∈ S := by rw [← hei]; exact (e i).2
          have hfi : f u₁ = i := by
            simp only [f, dif_pos hmem]
            apply e.injective
            exact Subtype.ext (by simp [e, hei])
          dsimp only [phi]
          rw [hfi, hT, hA, ← hei]; ring
      _ = ∑ i ∈ (extSet G a₀ x u_j 1).image f, phi i :=
          (Finset.sum_image (f := phi) (fun a ha b' hb' h => hf_inj ha hb' h)).symm
      _ ≤ ∑ i : Fin d, phi i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
            mul_nonneg (by positivity) (hterm_nn i)
  have hJ9_step := hJ9_b aVal gFin (ha_bd.trans (hR_small.trans (min_le_left _ _)))
    (fun i => (hg_bd i).trans (hR_small.trans (min_le_left _ _)))
  have hHm_lo : 1 / 2 ≤ Hm d b aVal (Fd d gFin) := hHm_lo_fn _ _ ha_bd hb_bd
  have hquad : C9 * (aVal ^ 2 + ∑ i : Fin d, gFin i ^ 2) ≤
      (Cstep / (R : ℝ)) * Hm d b aVal (Fd d gFin) := by
    have ha2 : aVal ^ 2 ≤ C7 ^ 2 / (R : ℝ) := by
      have := pow_le_pow_left₀ (abs_nonneg _) ha_bd 2
      rwa [sq_abs, div_pow, Real.sq_sqrt hRpos.le] at this
    have hg2 : ∑ i : Fin d, gFin i ^ 2 ≤ (d : ℝ) * (C7 ^ 2 / (R : ℝ)) := by
      calc ∑ i : Fin d, gFin i ^ 2
          ≤ ∑ _i : Fin d, (C7 ^ 2 / (R : ℝ)) := Finset.sum_le_sum fun i _ => by
            have := pow_le_pow_left₀ (abs_nonneg _) (hg_bd i) 2
            rwa [sq_abs, div_pow, Real.sq_sqrt hRpos.le] at this
        _ = (d : ℝ) * (C7 ^ 2 / (R : ℝ)) := by simp
    have hsum_bd : aVal ^ 2 + ∑ i : Fin d, gFin i ^ 2 ≤ ((d : ℝ) + 1) * C7 ^ 2 / (R : ℝ) := by
      have : C7 ^ 2 / (R : ℝ) + (d : ℝ) * (C7 ^ 2 / (R : ℝ)) =
          ((d : ℝ) + 1) * C7 ^ 2 / (R : ℝ) := by ring
      linarith
    have h1 : C9 * (aVal ^ 2 + ∑ i : Fin d, gFin i ^ 2) ≤
        C9 * (((d : ℝ) + 1) * C7 ^ 2 / (R : ℝ)) :=
      mul_le_mul_of_nonneg_left hsum_bd hC9
    have h2 : C9 * (((d : ℝ) + 1) * C7 ^ 2 / (R : ℝ)) = (Cstep / (R : ℝ)) * (1 / 2) := by
      rw [hCstepdef]; ring
    have h3 : (Cstep / (R : ℝ)) * (1 / 2) ≤ (Cstep / (R : ℝ)) * Hm d b aVal (Fd d gFin) :=
      mul_le_mul_of_nonneg_left hHm_lo (by positivity)
    linarith
  have havg_le : (d : ℝ)⁻¹ * ∑ i : Fin d,
        T0D d aVal gFin i ^ b * Hm d b (aNextD d aVal gFin i) (gFin i) ≤
      (1 + Cstep / (R : ℝ)) * Hm d b aVal (Fd d gFin) := by
    have := (abs_le.1 hJ9_step).2
    linarith
  rw [← hFd_eq]
  exact hsum_le.trans havg_le

/-- One-batch `b`-th moment bound for `T0Ref` via [J9] at exponent `b > 0`. -/
private lemma one_batch_rpow_bound {d : ℕ} (hd : 2 ≤ d)
    {b δ₀ C9 Cs : ℝ} (hb : 0 < b) (hδ₀ : 0 < δ₀) (hC9 : 0 ≤ C9) (hCs0 : 0 ≤ Cs)
    (hCs : ∀ h : ℕ, 1 ≤ h → |(SCAng.fwd d)^[h] 0 - (SCAng.fwd d)^[h - 1] 0| ≤ Cs / Real.sqrt h)
    (hJ9_b : ∀ (a : ℝ) (g : Fin d → ℝ), |a| ≤ δ₀ → (∀ w, |g w| ≤ δ₀) →
      |(d : ℝ)⁻¹ * ∑ v, T0D d a g v ^ b * Hm d b (aNextD d a g v) (g v) -
        Hm d b a (Fd d g)| ≤ C9 * (a ^ 2 + ∑ w, g w ^ 2))
    {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    (hR_small : (Cs / (1 - (d : ℝ)⁻¹)) / Real.sqrt R ≤ min δ₀ (1 / 2))
    (hR_H : b * (|alphaJ d| + |betaJ d|) * ((Cs / (1 - (d : ℝ)⁻¹)) / Real.sqrt R) ≤ 1 / 2)
    {W : V → ℝ} {O : Finset V} {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {a₀ x : V} (hadj : G.Adj a₀ x) {k : ℕ} (hk : k < nBat R θ)
    {u : List V} (hu : u ∈ rtPre G a₀ x (batAt R θ k).start)
    (hlive : liveAt G d c0 W O R θ a₀ x u k) (σ : V → Bool) :
    ∑ u_end ∈ extSet G a₀ x u (batAt R θ k).len, ((d : ℝ)⁻¹) ^ (batAt R θ k).len *
        (∏ s ∈ Ico (batAt R θ k).start ((batAt R θ k).start + (batAt R θ k).len),
          T0Ref d G R θ a₀ x u_end s σ ^ b) ≤
      4 * Real.exp (2 * C9 * ((d : ℝ) + 1) * (Cs / (1 - (d : ℝ)⁻¹)) ^ 2) := by
  set tk := (batAt R θ k).start
  set l := (batAt R θ k).len
  have hkb := batAt_bounds hc0 hR hθ hk
  set C7 : ℝ := Cs / (1 - (d : ℝ)⁻¹) with hC7def
  set Cstep : ℝ := 2 * C9 * ((d : ℝ) + 1) * C7 ^ 2 with hCstepdef
  have hC7_nn : 0 ≤ C7 := by
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have : (d : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by positivity) hd'
    exact div_nonneg hCs0 (by linarith)
  have hCstep_nn : 0 ≤ Cstep := by positivity
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hHm_bounds : ∀ a b' : ℝ, |a| ≤ C7 / Real.sqrt R → |b'| ≤ C7 / Real.sqrt R →
      1 / 2 ≤ Hm d b a b' ∧ Hm d b a b' ≤ 3 / 2 := by
    intro a b' ha hb'
    unfold Hm
    have hdiff : |b * (alphaJ d * a + betaJ d * b')| ≤ 1 / 2 := by
      calc |b * (alphaJ d * a + betaJ d * b')|
          = b * |alphaJ d * a + betaJ d * b'| := by rw [abs_mul, abs_of_pos hb]
        _ ≤ b * (|alphaJ d| * |a| + |betaJ d| * |b'|) := by
            gcongr; exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
        _ ≤ b * (|alphaJ d| * (C7 / Real.sqrt R) + |betaJ d| * (C7 / Real.sqrt R)) := by gcongr
        _ = b * (|alphaJ d| + |betaJ d|) * (C7 / Real.sqrt R) := by ring
        _ ≤ 1 / 2 := hR_H
    have := abs_le.1 hdiff
    constructor <;> linarith
  have hlu := (rtPre_props G hu).2.2.2.1
  have hmain : ∀ m ≤ l, ∀ u_j ∈ extSet G a₀ x u (l - m),
      ∑ u_end ∈ extSet G a₀ x u_j m, ((d : ℝ)⁻¹) ^ m *
          (∏ s ∈ Ico (tk + (l - m)) (tk + l), T0Ref d G R θ a₀ x u_end s σ ^ b) *
          Hm d b (aRef d G R θ a₀ x u_end σ (tk + l))
            (gRef d G R θ x u_end (tk + l - 1) (vtx x u_end (tk + l)) σ) ≤
        (1 + Cstep / (R : ℝ)) ^ m *
          Hm d b (aRef d G R θ a₀ x u_j σ (tk + (l - m)))
            (if m = 0 then gRef d G R θ x u_j (tk + l - 1) (vtx x u_j (tk + l)) σ
             else bRef d G R θ a₀ x u_j (tk + (l - m)) σ) := by
    intro m
    induction m with
    | zero =>
      intro _ u_j hu_j
      have hu_j_r : u_j ∈ rtPre G a₀ x (tk + l) := ((mem_extSet_iff G hu).1 hu_j).1
      rw [extSet_zero G hu_j_r]; simp
    | succ m ih =>
      intro hm u_j hu_j
      set j := l - (m + 1)
      have hj_lt : j < l := by omega
      have hsub_eq : l - m = j + 1 := by omega
      have hu_j_r : u_j ∈ rtPre G a₀ x (tk + j) := ((mem_extSet_iff G hu).1 hu_j).1
      have hlj := (rtPre_props G hu_j_r).2.2.2.1
      have htake_uj : u_j.take (tk + 1) = u.take (tk + 1) := by
        rw [((mem_extSet_iff G hu).1 hu_j).2, List.take_of_length_le (by omega)]
      have hlive_uj : liveAt G d c0 W O R θ a₀ x u_j k :=
        (liveAt_iff_of_take_eq G hc0 hR hθ htake_uj (by omega) (by omega) hk le_rfl).2 hlive
      obtain ⟨hstep_j, ha_j⟩ := ref_mem_sandI G hd hc0 hR hadj hθ hk (by omega) (by omega)
        hu_j_r hlive_uj σ
      obtain ⟨pa, hpa_mem, hpa_eq⟩ := ha_j (tk + j) le_rfl
      obtain ⟨_, hg_j⟩ := hstep_j (tk + j) le_rfl (by omega)
      rw [show m + 1 = 1 + m by omega, sum_extSet_split G hu_j_r 1 m]
      have hsplit_inner : ∀ u₁ ∈ extSet G a₀ x u_j 1,
          ∑ u_end ∈ extSet G a₀ x u₁ m, ((d : ℝ)⁻¹) ^ (1 + m) *
              (∏ s ∈ Ico (tk + j) (tk + l), T0Ref d G R θ a₀ x u_end s σ ^ b) *
              Hm d b (aRef d G R θ a₀ x u_end σ (tk + l))
                (gRef d G R θ x u_end (tk + l - 1) (vtx x u_end (tk + l)) σ) ≤
            (1 + Cstep / (R : ℝ)) ^ m *
              ((d : ℝ)⁻¹ * T0Ref d G R θ a₀ x u₁ (tk + j) σ ^ b *
                Hm d b (aRef d G R θ a₀ x u₁ σ (tk + j + 1))
                  (gRef d G R θ x u_j (tk + j) (vtx x u₁ (tk + j + 1)) σ)) := by
        intro u₁ hu₁
        have hu1_r : u₁ ∈ rtPre G a₀ x (tk + j + 1) := ((mem_extSet_iff G hu_j_r).1 hu₁).1
        have hl1 := (rtPre_props G hu1_r).2.2.2.1
        have htake_u1_j : u₁.take (tk + j + 1) = u_j.take (tk + j + 1) := by
          rw [((mem_extSet_iff G hu_j_r).1 hu₁).2, List.take_of_length_le (by omega)]
        have hu1_ext : u₁ ∈ extSet G a₀ x u (l - m) := by
          rw [mem_extSet_iff G hu, hsub_eq, ← add_assoc]
          refine ⟨hu1_r, ?_⟩
          have : u₁.take (tk + 1) = (u₁.take (tk + j + 1)).take (tk + 1) := by
            rw [List.take_take, Nat.min_eq_left (by omega)]
          rw [this, ((mem_extSet_iff G hu_j_r).1 hu₁).2, ((mem_extSet_iff G hu).1 hu_j).2]
        have htake_u1 : u₁.take (tk + 1) = u.take (tk + 1) := by
          rw [((mem_extSet_iff G hu).1 hu1_ext).2, List.take_of_length_le (by omega)]
        have hlive_u1 : liveAt G d c0 W O R θ a₀ x u₁ k :=
          (liveAt_iff_of_take_eq G hc0 hR hθ htake_u1 (by omega) (by omega) hk le_rfl).2 hlive
        have hT0_nn : 0 ≤ T0Ref d G R θ a₀ x u₁ (tk + j) σ ^ b := by
          have ha1 : |aRef d G R θ a₀ x u₁ σ (tk + j)| ≤ 1 / 2 := by
            rw [aRef_eq_of_take_eq G htake_u1_j (by omega) (by omega) le_rfl σ, hpa_eq]
            exact (abs_normMsg_le_of_mem_sandI hd hCs hR hpa_mem).trans
              (hR_small.trans (min_le_right _ _))
          have hg1 : ∀ w ∈ (kidsF G (prd a₀ u₁ (tk + j)) (vtx x u₁ (tk + j))).erase
              (vtx x u₁ (tk + j + 1)), |gRef d G R θ x u₁ (tk + j) w σ| ≤ 1 / 2 := by
            intro w hw
            rw [prd_eq_of_take_eq htake_u1_j (by omega) (by omega) le_rfl,
              vtx_eq_of_take_eq htake_u1_j (by omega) (by omega) le_rfl] at hw
            rw [gRef_eq_of_take_eq G htake_u1_j (by omega) (by omega) le_rfl w σ]
            obtain ⟨pg, hpg_m, hpg_e⟩ := hg_j w (Finset.mem_of_mem_erase hw)
            rw [hpg_e]
            exact (abs_normMsg_le_of_mem_sandI hd hCs hR hpg_m).trans
              (hR_small.trans (min_le_right _ _))
          exact (Real.rpow_pos_of_pos (T0Ref_pos G ha1 hg1) b).le
        have hrew : ∑ u_end ∈ extSet G a₀ x u₁ m, ((d : ℝ)⁻¹) ^ (1 + m) *
              (∏ s ∈ Ico (tk + j) (tk + l), T0Ref d G R θ a₀ x u_end s σ ^ b) *
              Hm d b (aRef d G R θ a₀ x u_end σ (tk + l))
                (gRef d G R θ x u_end (tk + l - 1) (vtx x u_end (tk + l)) σ) =
            (d : ℝ)⁻¹ * T0Ref d G R θ a₀ x u₁ (tk + j) σ ^ b *
              ∑ u_end ∈ extSet G a₀ x u₁ m, ((d : ℝ)⁻¹) ^ m *
                (∏ s ∈ Ico (tk + j + 1) (tk + l), T0Ref d G R θ a₀ x u_end s σ ^ b) *
                Hm d b (aRef d G R θ a₀ x u_end σ (tk + l))
                  (gRef d G R θ x u_end (tk + l - 1) (vtx x u_end (tk + l)) σ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u_end hu_end => ?_
          have hu_end_r : u_end ∈ rtPre G a₀ x (tk + l) := by
            simpa [show tk + j + 1 + m = tk + l by omega] using ((mem_extSet_iff G hu1_r).1 hu_end).1
          have hle := (rtPre_props G hu_end_r).2.2.2.1
          have htake_e : u_end.take (tk + j + 1 + 1) = u₁.take (tk + j + 1 + 1) := by
            rw [((mem_extSet_iff G hu1_r).1 hu_end).2, List.take_of_length_le (by omega)]
          have hT0 : T0Ref d G R θ a₀ x u_end (tk + j) σ = T0Ref d G R θ a₀ x u₁ (tk + j) σ :=
            T0Ref_eq_of_take_eq G htake_e (by omega) (by omega) le_rfl σ
          have hIco : Ico (tk + j) (tk + l) = insert (tk + j) (Ico (tk + j + 1) (tk + l)) := by
            ext s; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          have hprod_split : ∏ s ∈ Ico (tk + j) (tk + l), T0Ref d G R θ a₀ x u_end s σ ^ b =
              T0Ref d G R θ a₀ x u_end (tk + j) σ ^ b *
                ∏ s ∈ Ico (tk + j + 1) (tk + l), T0Ref d G R θ a₀ x u_end s σ ^ b := by
            rw [hIco, Finset.prod_insert (by simp)]
          rw [hprod_split, hT0, pow_add, pow_one]; ring
        rw [hrew]
        have hih := ih (by omega) u₁ hu1_ext
        have harg : (if m = 0 then gRef d G R θ x u₁ (tk + l - 1) (vtx x u₁ (tk + l)) σ
            else bRef d G R θ a₀ x u₁ (tk + (l - m)) σ) =
            gRef d G R θ x u_j (tk + j) (vtx x u₁ (tk + j + 1)) σ := by
          split_ifs with hm0
          · subst hm0
            rw [show tk + l - 1 = tk + j by omega, show tk + l = tk + j + 1 by omega]
            exact gRef_eq_of_take_eq G htake_u1_j (by omega) (by omega) le_rfl _ σ
          · rw [hsub_eq, show tk + (j + 1) = tk + j + 1 by omega]
            rw [bRef_succ_eq_gRef G hd hc0 hR hadj hθ hk (by omega) hu1_r hlive_u1 σ]
            exact gRef_eq_of_take_eq G htake_u1_j (by omega) (by omega) le_rfl _ σ
        rw [harg, hsub_eq, show tk + (j + 1) = tk + j + 1 by omega] at hih
        calc _ ≤ (d : ℝ)⁻¹ * T0Ref d G R θ a₀ x u₁ (tk + j) σ ^ b *
              ((1 + Cstep / (R : ℝ)) ^ m *
                Hm d b (aRef d G R θ a₀ x u₁ σ (tk + j + 1))
                  (gRef d G R θ x u_j (tk + j) (vtx x u₁ (tk + j + 1)) σ)) :=
            mul_le_mul_of_nonneg_left hih (mul_nonneg (by positivity) hT0_nn)
          _ = _ := by ring
      rw [if_neg (by omega : 1 + m ≠ 0)]
      calc ∑ u₁ ∈ extSet G a₀ x u_j 1, _
          ≤ ∑ u₁ ∈ extSet G a₀ x u_j 1, (1 + Cstep / (R : ℝ)) ^ m *
              ((d : ℝ)⁻¹ * T0Ref d G R θ a₀ x u₁ (tk + j) σ ^ b *
                Hm d b (aRef d G R θ a₀ x u₁ σ (tk + j + 1))
                  (gRef d G R θ x u_j (tk + j) (vtx x u₁ (tk + j + 1)) σ)) :=
            Finset.sum_le_sum hsplit_inner
        _ = (1 + Cstep / (R : ℝ)) ^ m * ∑ u₁ ∈ extSet G a₀ x u_j 1,
              (d : ℝ)⁻¹ * T0Ref d G R θ a₀ x u₁ (tk + j) σ ^ b *
                Hm d b (aRef d G R θ a₀ x u₁ σ (tk + j + 1))
                  (gRef d G R θ x u_j (tk + j) (vtx x u₁ (tk + j + 1)) σ) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (1 + Cstep / (R : ℝ)) ^ m *
              ((1 + Cstep / (R : ℝ)) * Hm d b (aRef d G R θ a₀ x u_j σ (tk + j))
                (bRef d G R θ a₀ x u_j (tk + j) σ)) :=
            mul_le_mul_of_nonneg_left
              (one_step_rpow_bound G hd hb hC9 hCs0 hCs hJ9_b hc0 hR hR_small hR_H hθ hadj hk
                hj_lt hu_j_r hlive_uj σ) (by positivity)
        _ = (1 + Cstep / (R : ℝ)) ^ (1 + m) * Hm d b (aRef d G R θ a₀ x u_j σ (tk + j))
              (bRef d G R θ a₀ x u_j (tk + j) σ) := by
            rw [pow_add, pow_one]; ring
  have hu_ext0 : u ∈ extSet G a₀ x u (l - l) := by
    rw [Nat.sub_self, extSet_zero G hu]; exact Finset.mem_singleton_self u
  have htop := hmain l le_rfl u hu_ext0
  rw [Nat.sub_self, add_zero, if_neg (by omega : l ≠ 0)] at htop
  have h_end_lo : ∀ u_end ∈ extSet G a₀ x u l,
      1 / 2 ≤ Hm d b (aRef d G R θ a₀ x u_end σ (tk + l))
        (gRef d G R θ x u_end (tk + l - 1) (vtx x u_end (tk + l)) σ) := by
    intro u_end hu_end
    have hu_end_r : u_end ∈ rtPre G a₀ x (tk + l) := ((mem_extSet_iff G hu).1 hu_end).1
    have hle := (rtPre_props G hu_end_r).2.2.2.1
    have htake_e : u_end.take (tk + 1) = u.take (tk + 1) := by
      rw [((mem_extSet_iff G hu).1 hu_end).2, List.take_of_length_le (by omega)]
    have hlive_e : liveAt G d c0 W O R θ a₀ x u_end k :=
      (liveAt_iff_of_take_eq G hc0 hR hθ htake_e (by omega) (by omega) hk le_rfl).2 hlive
    obtain ⟨hstep_e, ha_e⟩ := ref_mem_sandI G hd hc0 hR hadj hθ hk (by omega) le_rfl hu_end_r
      hlive_e σ
    obtain ⟨pa, hpa_m, hpa_e⟩ := ha_e (tk + l) le_rfl
    have hv_e : vtx x u_end (tk + l) ∈ kidsF G (prd a₀ u_end (tk + l - 1))
        (vtx x u_end (tk + l - 1)) := by
      have := rtPre_next_mem_kidsF G hu_end_r (t := tk + l - 1) (by omega)
      simpa [show tk + l - 1 + 1 = tk + l by omega] using this
    obtain ⟨pg, hpg_m, hpg_e⟩ := (hstep_e (tk + l - 1) (by omega) (by omega)).2 _ hv_e
    exact (hHm_bounds _ _
      (by rw [hpa_e]; exact abs_normMsg_le_of_mem_sandI hd hCs hR hpa_m)
      (by rw [hpg_e]; exact abs_normMsg_le_of_mem_sandI hd hCs hR hpg_m)).1
  have h_start_hi : Hm d b (aRef d G R θ a₀ x u σ tk) (bRef d G R θ a₀ x u tk σ) ≤ 2 := by
    obtain ⟨hstep_u, ha_u⟩ := ref_mem_sandI G hd hc0 hR hadj hθ hk le_rfl (by omega) hu hlive σ
    obtain ⟨pa, hpa_m, hpa_e⟩ := ha_u tk le_rfl
    obtain ⟨hcard0, hg0⟩ := hstep_u tk le_rfl (by omega)
    set S0 := kidsF G (prd a₀ u tk) (vtx x u tk)
    let e0 := (S0.equivFinOfCardEq hcard0).symm
    have hpf : ∀ i : Fin d, ∃ p ∈ SCAng.sandI d R, gRef d G R θ x u tk (e0 i).1 σ = normMsg d p :=
      fun i => hg0 (e0 i).1 (e0 i).2
    choose pf hpf_m hpf_e using hpf
    have hb_eq : bRef d G R θ a₀ x u tk σ = normMsg d (SCAng.fwdV (lamc d) pf) := by
      unfold bRef prodOne
      have hprod : ∏ w ∈ S0, (1 + gRef d G R θ x u tk w σ) =
          ∏ i : Fin d, (1 + normMsg d (pf i)) := by
        rw [← Finset.prod_coe_sort S0 (fun w => 1 + gRef d G R θ x u tk w σ)]
        rw [← Equiv.prod_comp e0 (fun w : {w // w ∈ S0} => 1 + gRef d G R θ x u tk w.1 σ)]
        exact Finset.prod_congr rfl fun i _ => by rw [hpf_e i]
      rw [hprod]
      exact normMsg_fwdV hd pf fun i => (sandI_mem_unit hd (hpf_m i)).2
    have hhi := (hHm_bounds (aRef d G R θ a₀ x u σ tk) (bRef d G R θ a₀ x u tk σ)
      (by rw [hpa_e]; exact abs_normMsg_le_of_mem_sandI hd hCs hR hpa_m)
      (by rw [hb_eq]; exact abs_normMsg_le_of_mem_sandI hd hCs hR (fwdV_mem_sandI hd hR hpf_m))).2
    linarith
  have hprod_nn : ∀ u_end ∈ extSet G a₀ x u l,
      0 ≤ ∏ s ∈ Ico tk (tk + l), T0Ref d G R θ a₀ x u_end s σ ^ b := by
    intro u_end hu_end
    have hu_end_r : u_end ∈ rtPre G a₀ x (tk + l) := ((mem_extSet_iff G hu).1 hu_end).1
    have hle := (rtPre_props G hu_end_r).2.2.2.1
    have htake_e : u_end.take (tk + 1) = u.take (tk + 1) := by
      rw [((mem_extSet_iff G hu).1 hu_end).2, List.take_of_length_le (by omega)]
    have hlive_e : liveAt G d c0 W O R θ a₀ x u_end k :=
      (liveAt_iff_of_take_eq G hc0 hR hθ htake_e (by omega) (by omega) hk le_rfl).2 hlive
    obtain ⟨hstep_e, ha_e⟩ := ref_mem_sandI G hd hc0 hR hadj hθ hk (by omega) le_rfl hu_end_r
      hlive_e σ
    refine Finset.prod_nonneg fun s hs => ?_
    rw [Finset.mem_Ico] at hs
    obtain ⟨pa, hpa_m, hpa_e⟩ := ha_e s (by omega)
    have ha1 : |aRef d G R θ a₀ x u_end σ s| ≤ 1 / 2 := by
      rw [hpa_e]
      exact (abs_normMsg_le_of_mem_sandI hd hCs hR hpa_m).trans (hR_small.trans (min_le_right _ _))
    have hg1 : ∀ w ∈ (kidsF G (prd a₀ u_end s) (vtx x u_end s)).erase (vtx x u_end (s + 1)),
        |gRef d G R θ x u_end s w σ| ≤ 1 / 2 := by
      intro w hw
      obtain ⟨pg, hpg_m, hpg_e⟩ := (hstep_e s (by omega) hs.2).2 w (Finset.mem_of_mem_erase hw)
      rw [hpg_e]
      exact (abs_normMsg_le_of_mem_sandI hd hCs hR hpg_m).trans (hR_small.trans (min_le_right _ _))
    exact (Real.rpow_pos_of_pos (T0Ref_pos G ha1 hg1) b).le
  have hhalf : (1 / 2 : ℝ) * ∑ u_end ∈ extSet G a₀ x u l, ((d : ℝ)⁻¹) ^ l *
        (∏ s ∈ Ico tk (tk + l), T0Ref d G R θ a₀ x u_end s σ ^ b) ≤
      (1 + Cstep / (R : ℝ)) ^ l * 2 := by
    rw [Finset.mul_sum]
    calc ∑ u_end ∈ extSet G a₀ x u l, (1 / 2) * (((d : ℝ)⁻¹) ^ l *
            (∏ s ∈ Ico tk (tk + l), T0Ref d G R θ a₀ x u_end s σ ^ b))
        ≤ ∑ u_end ∈ extSet G a₀ x u l, ((d : ℝ)⁻¹) ^ l *
            (∏ s ∈ Ico tk (tk + l), T0Ref d G R θ a₀ x u_end s σ ^ b) *
            Hm d b (aRef d G R θ a₀ x u_end σ (tk + l))
              (gRef d G R θ x u_end (tk + l - 1) (vtx x u_end (tk + l)) σ) :=
          Finset.sum_le_sum fun u_end hu_end => by
            have h1 := h_end_lo u_end hu_end
            have h2 : 0 ≤ ((d : ℝ)⁻¹) ^ l * ∏ s ∈ Ico tk (tk + l), T0Ref d G R θ a₀ x u_end s σ ^ b :=
              mul_nonneg (by positivity) (hprod_nn u_end hu_end)
            nlinarith
      _ ≤ (1 + Cstep / (R : ℝ)) ^ l *
            Hm d b (aRef d G R θ a₀ x u σ tk) (bRef d G R θ a₀ x u tk σ) := htop
      _ ≤ (1 + Cstep / (R : ℝ)) ^ l * 2 :=
          mul_le_mul_of_nonneg_left h_start_hi (by positivity)
  have hexp : (1 + Cstep / (R : ℝ)) ^ l ≤ Real.exp Cstep := by
    refine (one_add_div_pow_le_exp hCstep_nn hR).trans (Real.exp_le_exp.2 ?_)
    have hlR : (l : ℝ) ≤ R := by exact_mod_cast hkb.2.1
    calc Cstep * (l : ℝ) / (R : ℝ) ≤ Cstep * (R : ℝ) / (R : ℝ) := by gcongr
      _ = Cstep := mul_div_cancel_right₀ Cstep hRpos.ne'
  calc ∑ u_end ∈ extSet G a₀ x u l, ((d : ℝ)⁻¹) ^ l *
        (∏ s ∈ Ico tk (tk + l), T0Ref d G R θ a₀ x u_end s σ ^ b)
      ≤ 4 * (1 + Cstep / (R : ℝ)) ^ l := by linarith
    _ ≤ 4 * Real.exp Cstep := by gcongr

/-- Positivity of `T0Ref` at every step `< batEnd m` under `okBef m`. -/
private lemma T0Ref_pos_of_okBef {d : ℕ} (hd : 2 ≤ d)
    {Cs : ℝ} (hCs : ∀ h : ℕ, 1 ≤ h → |(SCAng.fwd d)^[h] 0 - (SCAng.fwd d)^[h - 1] 0| ≤ Cs / Real.sqrt h)
    {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    (hR_half : (Cs / (1 - (d : ℝ)⁻¹)) / Real.sqrt R ≤ 1 / 2)
    {W : V → ℝ} {O : Finset V} {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {a₀ x : V} (hadj : G.Adj a₀ x) {m : ℕ} (hm : m ≤ nBat R θ)
    {u : List V} (hu : u ∈ rtPre G a₀ x (batEnd R θ m))
    (hok : okBef G d c0 W O R θ a₀ x u m) (σ : V → Bool)
    {s : ℕ} (hs : s < batEnd R θ m) :
    0 < T0Ref d G R θ a₀ x u s σ := by
  obtain ⟨k', hk'm, hs1, hs2⟩ := exists_bat_covering hc0 hR hθ hm hs
  have hk'n : k' < nBat R θ := by omega
  have hlu := (rtPre_props G hu).2.2.2.1
  have hle_end : batEnd R θ (k' + 1) ≤ batEnd R θ m := batEnd_mono hc0 hR hθ (by omega) hm
  have hu_sub : u.take (batEnd R θ (k' + 1) + 1) ∈ rtPre G a₀ x (batEnd R θ (k' + 1)) :=
    rtPre_take G hu hle_end
  have hlen_sub := (rtPre_props G hu_sub).2.2.2.1
  have htk : (u.take (batEnd R θ (k' + 1) + 1)).take (batEnd R θ (k' + 1) + 1) =
      u.take (batEnd R θ (k' + 1) + 1) := by rw [List.take_take, Nat.min_self]
  have hlive_sub : liveAt G d c0 W O R θ a₀ x (u.take (batEnd R θ (k' + 1) + 1)) k' :=
    (liveAt_iff_of_take_eq G hc0 hR hθ htk (by omega) (by omega) hk'n
      (by rw [batEnd_succ hc0 hR hθ hk'n]; omega)).2 (fun r hr => hok r (by omega))
  obtain ⟨hstep_s, ha_s⟩ := ref_mem_sandI G hd hc0 hR hadj hθ hk'n
    (by rw [batEnd_succ hc0 hR hθ hk'n]; omega)
    (by rw [batEnd_succ hc0 hR hθ hk'n]) hu_sub hlive_sub σ
  have hs_end : s + 1 ≤ batEnd R θ (k' + 1) := by rw [batEnd_succ hc0 hR hθ hk'n]; omega
  rw [← T0Ref_eq_of_take_eq G htk (by omega) (by omega) hs_end σ]
  obtain ⟨pa, hpa_m, hpa_e⟩ := ha_s s (by omega)
  have ha1 : |aRef d G R θ a₀ x (u.take (batEnd R θ (k' + 1) + 1)) σ s| ≤ 1 / 2 := by
    rw [hpa_e]; exact (abs_normMsg_le_of_mem_sandI hd hCs hR hpa_m).trans hR_half
  have hg1 : ∀ w ∈ (kidsF G (prd a₀ (u.take (batEnd R θ (k' + 1) + 1)) s)
        (vtx x (u.take (batEnd R θ (k' + 1) + 1)) s)).erase
        (vtx x (u.take (batEnd R θ (k' + 1) + 1)) (s + 1)),
      |gRef d G R θ x (u.take (batEnd R θ (k' + 1) + 1)) s w σ| ≤ 1 / 2 := by
    intro w hw
    obtain ⟨pg, hpg_m, hpg_e⟩ := (hstep_s s (by omega) hs2).2 w (Finset.mem_of_mem_erase hw)
    rw [hpg_e]; exact (abs_normMsg_le_of_mem_sandI hd hCs hR hpg_m).trans hR_half
  exact T0Ref_pos G ha1 hg1

/-- Multi-batch `b`-th moment bound for any subset `P` of batches. -/
private lemma subset_batch_T0_rpow_bound {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {b δ₀ C9 Cs : ℝ} (hb : 0 < b) (hδ₀ : 0 < δ₀) (hC9 : 0 ≤ C9) (hCs0 : 0 ≤ Cs)
    (hCs : ∀ h : ℕ, 1 ≤ h → |(SCAng.fwd d)^[h] 0 - (SCAng.fwd d)^[h - 1] 0| ≤ Cs / Real.sqrt h)
    (hJ9_b : ∀ (a : ℝ) (g : Fin d → ℝ), |a| ≤ δ₀ → (∀ w, |g w| ≤ δ₀) →
      |(d : ℝ)⁻¹ * ∑ v, T0D d a g v ^ b * Hm d b (aNextD d a g v) (g v) -
        Hm d b a (Fd d g)| ≤ C9 * (a ^ 2 + ∑ w, g w ^ 2))
    {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    (hR_small : (Cs / (1 - (d : ℝ)⁻¹)) / Real.sqrt R ≤ min δ₀ (1 / 2))
    (hR_H : b * (|alphaJ d| + |betaJ d|) * ((Cs / (1 - (d : ℝ)⁻¹)) / Real.sqrt R) ≤ 1 / 2)
    {W : V → ℝ} {O : Finset V} {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {a₀ x : V} (hadj : G.Adj a₀ x) (σ : V → Bool)
    (P : ℕ → Prop) [DecidablePred P] :
    ∀ m ≤ nBat R θ,
      ∑ u ∈ rtPre G a₀ x (batEnd R θ m), ((d : ℝ)⁻¹) ^ (batEnd R θ m) *
          (if okBef G d c0 W O R θ a₀ x u m then
            ∏ k' ∈ (range m).filter P,
              ∏ s ∈ Ico (batEnd R θ k') (batEnd R θ (k' + 1)), T0Ref d G R θ a₀ x u s σ ^ b
          else 0) ≤
        (4 * Real.exp (2 * C9 * ((d : ℝ) + 1) * (Cs / (1 - (d : ℝ)⁻¹)) ^ 2)) ^ m := by
  set Cbat : ℝ := 4 * Real.exp (2 * C9 * ((d : ℝ) + 1) * (Cs / (1 - (d : ℝ)⁻¹)) ^ 2) with hCbat_def
  have hCbat_ge : 1 ≤ Cbat := by
    have h1 : 1 ≤ Real.exp (2 * C9 * ((d : ℝ) + 1) * (Cs / (1 - (d : ℝ)⁻¹)) ^ 2) :=
      Real.one_le_exp (by positivity)
    linarith
  have hR_half : (Cs / (1 - (d : ℝ)⁻¹)) / Real.sqrt R ≤ 1 / 2 :=
    hR_small.trans (min_le_right _ _)
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  intro m
  induction m with
  | zero =>
    intro _
    rw [batEnd_zero hc0 hR hθ]; simp only [pow_zero, one_mul, Finset.range_zero,
      Finset.filter_empty, Finset.prod_empty]
    calc ∑ u ∈ rtPre G a₀ x 0, (if okBef G d c0 W O R θ a₀ x u 0 then (1 : ℝ) else 0)
        ≤ ∑ _u ∈ rtPre G a₀ x 0, (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
      _ = ((rtPre G a₀ x 0).card : ℝ) := by simp
      _ ≤ 1 := by exact_mod_cast rtPre_zero_card_le G
  | succ m ih =>
    intro hm
    have hmlt : m < nBat R θ := by omega
    have hstep_end : batEnd R θ (m + 1) = batEnd R θ m + (batAt R θ m).len := by
      rw [batEnd_succ hc0 hR hθ hmlt, batEnd_lt R θ hmlt]
    rw [hstep_end, sum_rtPre_split G (batEnd R θ m) (batAt R θ m).len]
    have hinner : ∀ u ∈ rtPre G a₀ x (batEnd R θ m),
        ∑ u' ∈ extSet G a₀ x u (batAt R θ m).len,
            ((d : ℝ)⁻¹) ^ (batEnd R θ m + (batAt R θ m).len) *
            (if okBef G d c0 W O R θ a₀ x u' (m + 1) then
              ∏ k' ∈ (range (m + 1)).filter P,
                ∏ s ∈ Ico (batEnd R θ k') (batEnd R θ (k' + 1)), T0Ref d G R θ a₀ x u' s σ ^ b
            else 0) ≤
          Cbat * (((d : ℝ)⁻¹) ^ (batEnd R θ m) *
            (if okBef G d c0 W O R θ a₀ x u m then
              ∏ k' ∈ (range m).filter P,
                ∏ s ∈ Ico (batEnd R θ k') (batEnd R θ (k' + 1)), T0Ref d G R θ a₀ x u s σ ^ b
            else 0)) := by
      intro u hu
      have hlu := (rtPre_props G hu).2.2.2.1
      have hpre_ok : ∀ u' ∈ extSet G a₀ x u (batAt R θ m).len,
          okBef G d c0 W O R θ a₀ x u' (m + 1) ↔ liveAt G d c0 W O R θ a₀ x u m := by
        intro u' hu'
        have hu'r := ((mem_extSet_iff G hu).1 hu').1
        have hlu' := (rtPre_props G hu'r).2.2.2.1
        have htk : u'.take (batEnd R θ m + 1) = u.take (batEnd R θ m + 1) := by
          rw [((mem_extSet_iff G hu).1 hu').2, List.take_of_length_le (by omega)]
        unfold okBef liveAt
        refine forall_congr' fun k' => ?_
        constructor
        · intro h hk'
          have hk'n : k' < nBat R θ := by omega
          have hst : (batAt R θ k').start ≤ batEnd R θ m := by
            rw [← batEnd_lt R θ hk'n]; exact batEnd_mono hc0 hR hθ hk' (by omega)
          exact (chkAt_iff_of_take_eq G hc0 hR hθ htk (by omega) (by omega) hk'n hst).1
            (h (by omega))
        · intro h hk'
          have hk'n : k' < nBat R θ := by omega
          have hst : (batAt R θ k').start ≤ batEnd R θ m := by
            rw [← batEnd_lt R θ hk'n]; exact batEnd_mono hc0 hR hθ (by omega) (by omega)
          exact (chkAt_iff_of_take_eq G hc0 hR hθ htk (by omega) (by omega) hk'n hst).2
            (h (by omega))
      have hprev_nn_of_ok : okBef G d c0 W O R θ a₀ x u m →
          0 ≤ ∏ k' ∈ (range m).filter P,
            ∏ s ∈ Ico (batEnd R θ k') (batEnd R θ (k' + 1)), T0Ref d G R θ a₀ x u s σ ^ b := by
        intro hok
        refine Finset.prod_nonneg fun k' hk' => Finset.prod_nonneg fun s hs => ?_
        rw [Finset.mem_filter, Finset.mem_range] at hk'
        rw [Finset.mem_Ico] at hs
        have hsm : s < batEnd R θ m :=
          hs.2.trans_le (batEnd_mono hc0 hR hθ (by omega) (by omega))
        exact Real.rpow_nonneg
          (T0Ref_pos_of_okBef G hd hCs hc0 hR hR_half hθ hadj (by omega) hu hok σ hsm).le b
      by_cases hlive : liveAt G d c0 W O R θ a₀ x u m
      · have hok : okBef G d c0 W O R θ a₀ x u m := fun k' hk' => hlive k' (by omega)
        have hrew : ∑ u' ∈ extSet G a₀ x u (batAt R θ m).len,
              ((d : ℝ)⁻¹) ^ (batEnd R θ m + (batAt R θ m).len) *
              (if okBef G d c0 W O R θ a₀ x u' (m + 1) then
                ∏ k' ∈ (range (m + 1)).filter P,
                  ∏ s ∈ Ico (batEnd R θ k') (batEnd R θ (k' + 1)), T0Ref d G R θ a₀ x u' s σ ^ b
              else 0) =
            ((d : ℝ)⁻¹) ^ (batEnd R θ m) *
              (∏ k' ∈ (range m).filter P,
                ∏ s ∈ Ico (batEnd R θ k') (batEnd R θ (k' + 1)), T0Ref d G R θ a₀ x u s σ ^ b) *
              ∑ u' ∈ extSet G a₀ x u (batAt R θ m).len, ((d : ℝ)⁻¹) ^ (batAt R θ m).len *
                (if P m then
                  ∏ s ∈ Ico (batAt R θ m).start ((batAt R θ m).start + (batAt R θ m).len),
                    T0Ref d G R θ a₀ x u' s σ ^ b
                else 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u' hu' => ?_
          rw [if_pos ((hpre_ok u' hu').2 hlive), pow_add]
          have hu'r := ((mem_extSet_iff G hu).1 hu').1
          have hlu' := (rtPre_props G hu'r).2.2.2.1
          have htk : u'.take (batEnd R θ m + 1) = u.take (batEnd R θ m + 1) := by
            rw [((mem_extSet_iff G hu).1 hu').2, List.take_of_length_le (by omega)]
          have hprev_eq : ∏ k' ∈ (range m).filter P,
                ∏ s ∈ Ico (batEnd R θ k') (batEnd R θ (k' + 1)), T0Ref d G R θ a₀ x u' s σ ^ b =
              ∏ k' ∈ (range m).filter P,
                ∏ s ∈ Ico (batEnd R θ k') (batEnd R θ (k' + 1)), T0Ref d G R θ a₀ x u s σ ^ b := by
            refine Finset.prod_congr rfl fun k' hk' => Finset.prod_congr rfl fun s hs => ?_
            rw [Finset.mem_filter, Finset.mem_range] at hk'
            rw [Finset.mem_Ico] at hs
            have hle_end : batEnd R θ (k' + 1) ≤ batEnd R θ m :=
              batEnd_mono hc0 hR hθ (by omega) (by omega)
            rw [T0Ref_eq_of_take_eq G htk (by omega) (by omega) (by omega) σ]
          rw [Finset.range_add_one, Finset.filter_insert]
          split_ifs with hPm
          · rw [Finset.prod_insert (by simp), hprev_eq, batEnd_lt R θ hmlt,
              batEnd_succ hc0 hR hθ hmlt]
            ring
          · rw [hprev_eq]; ring
        rw [hrew, if_pos hok]
        have htail_le : ∑ u' ∈ extSet G a₀ x u (batAt R θ m).len,
              ((d : ℝ)⁻¹) ^ (batAt R θ m).len *
                (if P m then
                  ∏ s ∈ Ico (batAt R θ m).start ((batAt R θ m).start + (batAt R θ m).len),
                    T0Ref d G R θ a₀ x u' s σ ^ b
                else 1) ≤ Cbat := by
          split_ifs with hPm
          · have hu_st : u ∈ rtPre G a₀ x (batAt R θ m).start := by
              rwa [← batEnd_lt R θ hmlt]
            exact one_batch_rpow_bound G hd hb hδ₀ hC9 hCs0 hCs hJ9_b hc0 hR hR_small hR_H hθ
              hadj hmlt hu_st hlive σ
          · simp only [mul_one, Finset.sum_const, nsmul_eq_mul]
            have hcard_le : ((extSet G a₀ x u (batAt R θ m).len).card : ℝ) ≤
                (d : ℝ) ^ (batAt R θ m).len := by
              exact_mod_cast card_extSet_le G hdeg hadj hu (batAt R θ m).len
            have hle1 : ((extSet G a₀ x u (batAt R θ m).len).card : ℝ) *
                ((d : ℝ)⁻¹) ^ (batAt R θ m).len ≤ 1 := by
              calc _ ≤ (d : ℝ) ^ (batAt R θ m).len * ((d : ℝ)⁻¹) ^ (batAt R θ m).len := by gcongr
                _ = ((d : ℝ) * (d : ℝ)⁻¹) ^ (batAt R θ m).len := (mul_pow _ _ _).symm
                _ = 1 := by rw [mul_inv_cancel₀ hdpos.ne', one_pow]
            linarith
        have hcoeff_nn : 0 ≤ ((d : ℝ)⁻¹) ^ (batEnd R θ m) *
            ∏ k' ∈ (range m).filter P,
              ∏ s ∈ Ico (batEnd R θ k') (batEnd R θ (k' + 1)), T0Ref d G R θ a₀ x u s σ ^ b :=
          mul_nonneg (by positivity) (hprev_nn_of_ok hok)
        calc _ ≤ ((d : ℝ)⁻¹) ^ (batEnd R θ m) *
              (∏ k' ∈ (range m).filter P,
                ∏ s ∈ Ico (batEnd R θ k') (batEnd R θ (k' + 1)), T0Ref d G R θ a₀ x u s σ ^ b) *
              Cbat := mul_le_mul_of_nonneg_left htail_le hcoeff_nn
          _ = Cbat * (((d : ℝ)⁻¹) ^ (batEnd R θ m) *
              ∏ k' ∈ (range m).filter P,
                ∏ s ∈ Ico (batEnd R θ k') (batEnd R θ (k' + 1)), T0Ref d G R θ a₀ x u s σ ^ b) := by
              ring
      · have hzero : ∑ u' ∈ extSet G a₀ x u (batAt R θ m).len,
            ((d : ℝ)⁻¹) ^ (batEnd R θ m + (batAt R θ m).len) *
            (if okBef G d c0 W O R θ a₀ x u' (m + 1) then
              ∏ k' ∈ (range (m + 1)).filter P,
                ∏ s ∈ Ico (batEnd R θ k') (batEnd R θ (k' + 1)), T0Ref d G R θ a₀ x u' s σ ^ b
            else 0) = 0 :=
          Finset.sum_eq_zero fun u' hu' => by
            rw [if_neg (fun h => hlive ((hpre_ok u' hu').1 h)), mul_zero]
        rw [hzero]
        refine mul_nonneg (by linarith) (mul_nonneg (by positivity) ?_)
        split_ifs with hok
        · exact hprev_nn_of_ok hok
        · exact le_rfl
    calc ∑ u ∈ rtPre G a₀ x (batEnd R θ m), _
        ≤ ∑ u ∈ rtPre G a₀ x (batEnd R θ m), Cbat * (((d : ℝ)⁻¹) ^ (batEnd R θ m) *
            (if okBef G d c0 W O R θ a₀ x u m then
              ∏ k' ∈ (range m).filter P,
                ∏ s ∈ Ico (batEnd R θ k') (batEnd R θ (k' + 1)), T0Ref d G R θ a₀ x u s σ ^ b
            else 0)) := Finset.sum_le_sum hinner
      _ = Cbat * ∑ u ∈ rtPre G a₀ x (batEnd R θ m), ((d : ℝ)⁻¹) ^ (batEnd R θ m) *
            (if okBef G d c0 W O R θ a₀ x u m then
              ∏ k' ∈ (range m).filter P,
                ∏ s ∈ Ico (batEnd R θ k') (batEnd R θ (k' + 1)), T0Ref d G R θ a₀ x u s σ ^ b
            else 0) := (Finset.mul_sum _ _ _).symm
      _ ≤ Cbat * Cbat ^ m := mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith)
      _ = Cbat ^ (m + 1) := by rw [pow_succ']

/-- Unified `b`-th moment bound for `Jm h_cur * partP (blkStart h_cur) (batEnd m)` via [J8]+[J9]. -/
private lemma mult_rpow_bound {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {b lamLo Cb c0 ρ κ C8 δ₀ C9 Cs : ℝ} {K : ℕ}
    (hb : 1 ≤ b) (hc0 : 0 < c0) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hκ : 0 < κ) (hC8 : 0 ≤ C8)
    (hδ₀ : 0 < δ₀) (hC9 : 0 ≤ C9) (hCs0 : 0 ≤ Cs)
    (hCs : ∀ h : ℕ, 1 ≤ h → |(SCAng.fwd d)^[h] 0 - (SCAng.fwd d)^[h - 1] 0| ≤ Cs / Real.sqrt h)
    (hJ9_b : ∀ (a : ℝ) (g : Fin d → ℝ), |a| ≤ δ₀ → (∀ w, |g w| ≤ δ₀) →
      |(d : ℝ)⁻¹ * ∑ v, T0D d a g v ^ b * Hm d b (aNextD d a g v) (g v) -
        Hm d b a (Fd d g)| ≤ C9 * (a ^ 2 + ∑ w, g w ^ 2))
    {lam : V → ℝ} {O : Finset V} {W : V → ℝ} {a₀ x : V}
    (hrow : RowOK G d lamLo Cb lam O W a₀ x)
    (hR1 : 1 ≤ Rsc G d c0 W x)
    (hR_small : (Cs / (1 - (d : ℝ)⁻¹)) / Real.sqrt (Rsc G d c0 W x) ≤ min δ₀ (1 / 2))
    (hR_H : b * (|alphaJ d| + |betaJ d|) *
      ((Cs / (1 - (d : ℝ)⁻¹)) / Real.sqrt (Rsc G d c0 W x)) ≤ 1 / 2)
    (hJ8_at : ∀ θ ∈ parSet c0 K (Rsc G d c0 W x), ∀ t₀ t₁ : ℕ, t₀ ≤ t₁ → t₁ ≤ totLen θ →
      t₁ - t₀ ≤ Bc c0 K * Rsc G d c0 W x → ∀ u ∈ rtPre G a₀ x t₁,
      (∀ k < nBat (Rsc G d c0 W x) θ, (batAt (Rsc G d c0 W x) θ k).start < t₁ →
        chkAt G d c0 W O (Rsc G d c0 W x) θ a₀ x u k) →
      ∀ σ : V → Bool, 0 < SCProb.hcMu G lam σ →
        |∏ s ∈ Ico t₀ t₁, (-stepF G d lam (Rsc G d c0 W x) θ a₀ x u s σ) -
            ∏ s ∈ Ico t₀ t₁, T0Ref d G (Rsc G d c0 W x) θ a₀ x u s σ| ≤
          C8 * (ρ ^ t₀ + (Rsc G d c0 W x : ℝ) * Real.exp (-(κ * (Rsc G d c0 W x : ℝ)))) *
            ∏ s ∈ Ico t₀ t₁, T0Ref d G (Rsc G d c0 W x) θ a₀ x u s σ)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K (Rsc G d c0 W x))
    {m h_cur : ℕ} (hm : m ≤ nBat (Rsc G d c0 W x) θ) (hh : h_cur ≤ K)
    (hlo_blk : blkStart θ h_cur ≤ batEnd (Rsc G d c0 W x) θ m)
    (hhi_blk : batEnd (Rsc G d c0 W x) θ m ≤ blkStart θ (h_cur + 1))
    {σ : V → Bool} (hσ : 0 < SCProb.hcMu G lam σ) :
    ∑ u ∈ rtPre G a₀ x (batEnd (Rsc G d c0 W x) θ m),
        ((d : ℝ)⁻¹) ^ (batEnd (Rsc G d c0 W x) θ m) *
        (if okBef G d c0 W O (Rsc G d c0 W x) θ a₀ x u m then
          |Jm G d lam (Rsc G d c0 W x) θ a₀ x u h_cur σ *
            partP G d lam (Rsc G d c0 W x) θ a₀ x u (blkStart θ h_cur)
              (batEnd (Rsc G d c0 W x) θ m) σ| ^ b
        else 0) ≤
      (1 + C8 * (1 + κ⁻¹)) ^ (((K + 1 : ℕ) : ℝ) * b) * ((2 : ℝ) ^ K) ^ b *
        (4 * Real.exp (2 * C9 * ((d : ℝ) + 1) * (Cs / (1 - (d : ℝ)⁻¹)) ^ 2)) ^ (K * nbMax c0) := by
  set R := Rsc G d c0 W x
  set CJ8 : ℝ := 1 + C8 * (1 + κ⁻¹) with hCJ8_def
  set Cbat : ℝ := 4 * Real.exp (2 * C9 * ((d : ℝ) + 1) * (Cs / (1 - (d : ℝ)⁻¹)) ^ 2) with hCbat_def
  have hb0 : 0 < b := by linarith
  have hCJ8_ge : 1 ≤ CJ8 := by
    rw [hCJ8_def]; have : 0 ≤ C8 * (1 + κ⁻¹) := by positivity
    linarith
  have hCbat_ge : 1 ≤ Cbat := by
    rw [hCbat_def]
    have h1 : 1 ≤ Real.exp (2 * C9 * ((d : ℝ) + 1) * (Cs / (1 - (d : ℝ)⁻¹)) ^ 2) :=
      Real.one_le_exp (by positivity)
    linarith
  have hR_half : (Cs / (1 - (d : ℝ)⁻¹)) / Real.sqrt R ≤ 1 / 2 :=
    hR_small.trans (min_le_right _ _)
  have hpartP_bd : ∀ u ∈ rtPre G a₀ x (batEnd R θ m), okBef G d c0 W O R θ a₀ x u m →
      ∀ t₀ t₁ : ℕ, t₀ ≤ t₁ → t₁ ≤ batEnd R θ m →
        |partP G d lam R θ a₀ x u t₀ t₁ σ| ≤ CJ8 * ∏ s ∈ Ico t₀ t₁, T0Ref d G R θ a₀ x u s σ := by
    intro u hu hok t₀ t₁ ht01 ht1m
    have hlu := (rtPre_props G hu).2.2.2.1
    have ht1_tot : t₁ ≤ totLen θ := ht1m.trans (batEnd_le_totLen hc0 hR1 hθ hm)
    have hdiff_le : t₁ - t₀ ≤ Bc c0 K * R := (Nat.sub_le t₁ t₀).trans
      (ht1_tot.trans (totLen_le_Bc hc0 hR1 hθ))
    have hu_sub : u.take (t₁ + 1) ∈ rtPre G a₀ x t₁ := rtPre_take G hu ht1m
    have hlsub := (rtPre_props G hu_sub).2.2.2.1
    have htk : (u.take (t₁ + 1)).take (t₁ + 1) = u.take (t₁ + 1) := by
      rw [List.take_take, Nat.min_self]
    have hchk_sub : ∀ k < nBat R θ, (batAt R θ k).start < t₁ →
        chkAt G d c0 W O R θ a₀ x (u.take (t₁ + 1)) k := by
      intro k hk hlt
      have hkm : k < m := by
        by_contra hge
        push Not at hge
        have := batEnd_mono hc0 hR1 hθ hge (by omega : k ≤ nBat R θ)
        rw [batEnd_lt R θ hk] at this; omega
      exact (chkAt_iff_of_take_eq G hc0 hR1 hθ htk (by omega) (by omega) hk (by omega)).2
        (hok k hkm)
    have hj8 := hJ8_at θ hθ t₀ t₁ ht01 ht1_tot hdiff_le (u.take (t₁ + 1)) hu_sub hchk_sub σ hσ
    have hstep_eq : ∏ s ∈ Ico t₀ t₁, (-stepF G d lam R θ a₀ x (u.take (t₁ + 1)) s σ) =
        ∏ s ∈ Ico t₀ t₁, (-stepF G d lam R θ a₀ x u s σ) :=
      Finset.prod_congr rfl fun s hs => by
        rw [Finset.mem_Ico] at hs
        rw [stepF_eq_of_take_eq G hc0 hR1 hθ htk (by omega) (by omega) (by omega) (by omega) σ]
    have hT0_eq : ∏ s ∈ Ico t₀ t₁, T0Ref d G R θ a₀ x (u.take (t₁ + 1)) s σ =
        ∏ s ∈ Ico t₀ t₁, T0Ref d G R θ a₀ x u s σ :=
      Finset.prod_congr rfl fun s hs => by
        rw [Finset.mem_Ico] at hs
        rw [T0Ref_eq_of_take_eq G htk (by omega) (by omega) (by omega) σ]
    rw [hstep_eq, hT0_eq] at hj8
    have hT0_nn : 0 ≤ ∏ s ∈ Ico t₀ t₁, T0Ref d G R θ a₀ x u s σ :=
      Finset.prod_nonneg fun s hs =>
        (T0Ref_pos_of_okBef G hd hCs hc0 hR1 hR_half hθ hrow.dart hm hu hok σ
          (by rw [Finset.mem_Ico] at hs; omega)).le
    have hρ_le : ρ ^ t₀ ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
    have hexp_le : (R : ℝ) * Real.exp (-(κ * (R : ℝ))) ≤ κ⁻¹ :=
      mul_exp_neg_le_inv hκ (R : ℝ) (Nat.cast_nonneg R)
    have habs_eq : |partP G d lam R θ a₀ x u t₀ t₁ σ| =
        |∏ s ∈ Ico t₀ t₁, (-stepF G d lam R θ a₀ x u s σ)| := by
      unfold partP
      rw [Finset.abs_prod, Finset.abs_prod]
      exact Finset.prod_congr rfl fun s _ => (abs_neg _).symm
    rw [habs_eq]
    have htri : |∏ s ∈ Ico t₀ t₁, (-stepF G d lam R θ a₀ x u s σ)| ≤
        |∏ s ∈ Ico t₀ t₁, (-stepF G d lam R θ a₀ x u s σ) -
          ∏ s ∈ Ico t₀ t₁, T0Ref d G R θ a₀ x u s σ| +
        ∏ s ∈ Ico t₀ t₁, T0Ref d G R θ a₀ x u s σ := by
      have := abs_add_le
        (∏ s ∈ Ico t₀ t₁, (-stepF G d lam R θ a₀ x u s σ) -
          ∏ s ∈ Ico t₀ t₁, T0Ref d G R θ a₀ x u s σ)
        (∏ s ∈ Ico t₀ t₁, T0Ref d G R θ a₀ x u s σ)
      rwa [sub_add_cancel, abs_of_nonneg hT0_nn] at this
    calc |∏ s ∈ Ico t₀ t₁, (-stepF G d lam R θ a₀ x u s σ)|
        ≤ C8 * (ρ ^ t₀ + (R : ℝ) * Real.exp (-(κ * (R : ℝ)))) *
            ∏ s ∈ Ico t₀ t₁, T0Ref d G R θ a₀ x u s σ +
          ∏ s ∈ Ico t₀ t₁, T0Ref d G R θ a₀ x u s σ := by linarith
      _ ≤ C8 * (1 + κ⁻¹) * ∏ s ∈ Ico t₀ t₁, T0Ref d G R θ a₀ x u s σ +
          ∏ s ∈ Ico t₀ t₁, T0Ref d G R θ a₀ x u s σ := by gcongr
      _ = CJ8 * ∏ s ∈ Ico t₀ t₁, T0Ref d G R θ a₀ x u s σ := by rw [hCJ8_def]; ring
  -- Pointwise expansion of `|Jm h_cur * partP (blkStart h_cur) (batEnd m)|^b` into `2^{h_cur}` subsets
  have hpt : ∀ u ∈ rtPre G a₀ x (batEnd R θ m), okBef G d c0 W O R θ a₀ x u m →
      |Jm G d lam R θ a₀ x u h_cur σ *
          partP G d lam R θ a₀ x u (blkStart θ h_cur) (batEnd R θ m) σ| ^ b ≤
        CJ8 ^ (((K + 1 : ℕ) : ℝ) * b) * ((2 : ℝ) ^ K) ^ (b - 1) *
          ∑ S ∈ (range h_cur).powerset,
            ∏ k' ∈ (range m).filter (fun k' => (batAt R θ k').blk ∈ insert h_cur S),
              ∏ s ∈ Ico (batEnd R θ k') (batEnd R θ (k' + 1)), T0Ref d G R θ a₀ x u s σ ^ b := by
    intro u hu hok
    let Tblk : ℕ → ℝ := fun h' =>
      ∏ s ∈ Ico (blkStart θ h') (blkStart θ (h' + 1)), T0Ref d G R θ a₀ x u s σ
    let Tcur : ℝ := ∏ s ∈ Ico (blkStart θ h_cur) (batEnd R θ m), T0Ref d G R θ a₀ x u s σ
    have hTblk_nn : ∀ h' < h_cur, 0 ≤ Tblk h' := fun h' hh' =>
      Finset.prod_nonneg fun s hs =>
        (T0Ref_pos_of_okBef G hd hCs hc0 hR1 hR_half hθ hrow.dart hm hu hok σ
          (by rw [Finset.mem_Ico] at hs
              exact hs.2.trans_le ((blkStart_mono θ (by omega)).trans hlo_blk))).le
    have hTcur_nn : 0 ≤ Tcur := Finset.prod_nonneg fun s hs =>
      (T0Ref_pos_of_okBef G hd hCs hc0 hR1 hR_half hθ hrow.dart hm hu hok σ
        (Finset.mem_Ico.1 hs).2).le
    have hJm_bd : |Jm G d lam R θ a₀ x u h_cur σ| ≤
        CJ8 ^ h_cur * ∏ h' ∈ range h_cur, (1 + Tblk h') := by
      unfold Jm
      have hconst : CJ8 ^ h_cur = ∏ _h' ∈ range h_cur, CJ8 := by simp
      rw [Finset.abs_prod, hconst, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun h' hh' => ?_
      rw [Finset.mem_range] at hh'
      have h1 : |blkW G d lam R θ a₀ x u h' σ - 1| ≤ 1 + |blkW G d lam R θ a₀ x u h' σ| := by
        calc |blkW G d lam R θ a₀ x u h' σ - 1|
            = |blkW G d lam R θ a₀ x u h' σ + (-1)| := by ring_nf
          _ ≤ |blkW G d lam R θ a₀ x u h' σ| + |-1| := abs_add_le _ _
          _ = 1 + |blkW G d lam R θ a₀ x u h' σ| := by norm_num; ring
      have h2 : |blkW G d lam R θ a₀ x u h' σ| ≤ CJ8 * Tblk h' :=
        hpartP_bd u hu hok (blkStart θ h') (blkStart θ (h' + 1))
          (blkStart_mono θ (Nat.le_succ h'))
          ((blkStart_mono θ (by omega)).trans hlo_blk)
      nlinarith [hTblk_nn h' hh']
    have hcur_bd : |partP G d lam R θ a₀ x u (blkStart θ h_cur) (batEnd R θ m) σ| ≤ CJ8 * Tcur :=
      hpartP_bd u hu hok (blkStart θ h_cur) (batEnd R θ m) hlo_blk le_rfl
    have hS_eq : ∀ S ∈ (range h_cur).powerset,
        (∏ h' ∈ S, Tblk h') * Tcur =
          ∏ k' ∈ (range m).filter (fun k' => (batAt R θ k').blk ∈ insert h_cur S),
            ∏ s ∈ Ico (batEnd R θ k') (batEnd R θ (k' + 1)), T0Ref d G R θ a₀ x u s σ := by
      intro S hS
      rw [prod_Ico_batches hc0 hR1 hθ hm]
      have hSsub : ∀ h' ∈ S, h' < h_cur := fun h' hh' =>
        Finset.mem_range.1 (Finset.mem_powerset.1 hS hh')
      have hpart : (Ico 0 (batEnd R θ m)).filter
            (fun s => (batAt R θ (batOf R θ s)).blk ∈ insert h_cur S) =
          Ico (blkStart θ h_cur) (batEnd R θ m) ∪
            S.biUnion (fun h' => Ico (blkStart θ h') (blkStart θ (h' + 1))) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_union,
          Finset.mem_biUnion, zero_le, true_and]
        constructor
        · rintro ⟨hsm, hmem⟩
          have hstot : s < totLen θ := hsm.trans_le (batEnd_le_totLen hc0 hR1 hθ hm)
          rcases hmem with heq | hmemS
          · left
            have hiff := (batAt_batOf_blk_iff hc0 hR1 hθ hstot).1 heq
            exact ⟨hiff.1, hsm⟩
          · right
            refine ⟨(batAt R θ (batOf R θ s)).blk, hmemS, ?_⟩
            exact (batAt_batOf_blk_iff hc0 hR1 hθ hstot).1 rfl
        · rintro (⟨h1, h2⟩ | ⟨h', hh'S, h1, h2⟩)
          · have hstot : s < totLen θ := h2.trans_le (batEnd_le_totLen hc0 hR1 hθ hm)
            exact ⟨h2, Or.inl ((batAt_batOf_blk_iff hc0 hR1 hθ hstot).2
              ⟨h1, h2.trans_le hhi_blk⟩)⟩
          · have hh'lt : h' < h_cur := hSsub h' hh'S
            have hsm : s < batEnd R θ m :=
              h2.trans_le ((blkStart_mono θ (by omega)).trans hlo_blk)
            have hstot : s < totLen θ := hsm.trans_le (batEnd_le_totLen hc0 hR1 hθ hm)
            exact ⟨hsm, Or.inr (by rwa [(batAt_batOf_blk_iff hc0 hR1 hθ hstot).2 ⟨h1, h2⟩])⟩
      rw [hpart]
      have hdisj_cur : Disjoint (Ico (blkStart θ h_cur) (batEnd R θ m))
          (S.biUnion (fun h' => Ico (blkStart θ h') (blkStart θ (h' + 1)))) := by
        rw [Finset.disjoint_left]
        intro s hs1 hs2
        rw [Finset.mem_Ico] at hs1
        rw [Finset.mem_biUnion] at hs2
        obtain ⟨h', hh'S, hs2⟩ := hs2
        rw [Finset.mem_Ico] at hs2
        have hh'lt : h' < h_cur := hSsub h' hh'S
        have := blkStart_mono θ (by omega : h' + 1 ≤ h_cur)
        omega
      have hpair_disj : (S : Set ℕ).PairwiseDisjoint
          (fun h' => Ico (blkStart θ h') (blkStart θ (h' + 1))) := by
        intro h₁ _ h₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro s hs1 hs2
        rw [Finset.mem_Ico] at hs1 hs2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := blkStart_mono θ (by omega : h₁ + 1 ≤ h₂); omega
        · have := blkStart_mono θ (by omega : h₂ + 1 ≤ h₁); omega
      rw [Finset.prod_union hdisj_cur, Finset.prod_biUnion hpair_disj, mul_comm]
    have hprod_le : |Jm G d lam R θ a₀ x u h_cur σ *
          partP G d lam R θ a₀ x u (blkStart θ h_cur) (batEnd R θ m) σ| ≤
        CJ8 ^ (K + 1) * ∑ S ∈ (range h_cur).powerset,
          ∏ k' ∈ (range m).filter (fun k' => (batAt R θ k').blk ∈ insert h_cur S),
            ∏ s ∈ Ico (batEnd R θ k') (batEnd R θ (k' + 1)), T0Ref d G R θ a₀ x u s σ := by
      rw [abs_mul]
      have h1 : |Jm G d lam R θ a₀ x u h_cur σ| *
            |partP G d lam R θ a₀ x u (blkStart θ h_cur) (batEnd R θ m) σ| ≤
          CJ8 ^ (h_cur + 1) * ((∏ h' ∈ range h_cur, (1 + Tblk h')) * Tcur) := by
        calc |Jm G d lam R θ a₀ x u h_cur σ| *
              |partP G d lam R θ a₀ x u (blkStart θ h_cur) (batEnd R θ m) σ|
            ≤ (CJ8 ^ h_cur * ∏ h' ∈ range h_cur, (1 + Tblk h')) * (CJ8 * Tcur) :=
              mul_le_mul hJm_bd hcur_bd (abs_nonneg _)
                (mul_nonneg (by positivity) (Finset.prod_nonneg fun h' hh' =>
                  by linarith [hTblk_nn h' (Finset.mem_range.1 hh')]))
          _ = CJ8 ^ (h_cur + 1) * ((∏ h' ∈ range h_cur, (1 + Tblk h')) * Tcur) := by
              rw [pow_succ]; ring
      have h2 : (∏ h' ∈ range h_cur, (1 + Tblk h')) * Tcur =
          ∑ S ∈ (range h_cur).powerset,
            ∏ k' ∈ (range m).filter (fun k' => (batAt R θ k').blk ∈ insert h_cur S),
              ∏ s ∈ Ico (batEnd R θ k') (batEnd R θ (k' + 1)), T0Ref d G R θ a₀ x u s σ := by
        rw [Finset.prod_one_add, Finset.sum_mul]
        exact Finset.sum_congr rfl fun S hS => hS_eq S hS
      have hpow_mono : CJ8 ^ (h_cur + 1) ≤ CJ8 ^ (K + 1) :=
        pow_le_pow_right₀ hCJ8_ge (by omega)
      have hsum_nn : 0 ≤ ∑ S ∈ (range h_cur).powerset,
          ∏ k' ∈ (range m).filter (fun k' => (batAt R θ k').blk ∈ insert h_cur S),
            ∏ s ∈ Ico (batEnd R θ k') (batEnd R θ (k' + 1)), T0Ref d G R θ a₀ x u s σ := by
        rw [← h2]
        exact mul_nonneg (Finset.prod_nonneg fun h' hh' =>
          by linarith [hTblk_nn h' (Finset.mem_range.1 hh')]) hTcur_nn
      exact h1.trans (by rw [h2]; exact mul_le_mul_of_nonneg_right hpow_mono hsum_nn)
    have hcard_pow : ((range h_cur).powerset.card : ℝ) ≤ (2 : ℝ) ^ K := by
      rw [Finset.card_powerset, Finset.card_range]; push_cast
      exact pow_le_pow_right₀ (by norm_num) hh
    have hterm_rpow : ∀ S ∈ (range h_cur).powerset,
        |∏ k' ∈ (range m).filter (fun k' => (batAt R θ k').blk ∈ insert h_cur S),
            ∏ s ∈ Ico (batEnd R θ k') (batEnd R θ (k' + 1)), T0Ref d G R θ a₀ x u s σ| ^ b =
          ∏ k' ∈ (range m).filter (fun k' => (batAt R θ k').blk ∈ insert h_cur S),
            ∏ s ∈ Ico (batEnd R θ k') (batEnd R θ (k' + 1)), T0Ref d G R θ a₀ x u s σ ^ b := by
      intro S _
      have hnn1 : ∀ k' ∈ (range m).filter (fun k' => (batAt R θ k').blk ∈ insert h_cur S),
          0 ≤ ∏ s ∈ Ico (batEnd R θ k') (batEnd R θ (k' + 1)), T0Ref d G R θ a₀ x u s σ := by
        intro k' hk'
        rw [Finset.mem_filter, Finset.mem_range] at hk'
        exact Finset.prod_nonneg fun s hs =>
          (T0Ref_pos_of_okBef G hd hCs hc0 hR1 hR_half hθ hrow.dart hm hu hok σ
            ((Finset.mem_Ico.1 hs).2.trans_le (batEnd_mono hc0 hR1 hθ (by omega) hm))).le
      rw [abs_of_nonneg (Finset.prod_nonneg hnn1), ← Real.finsetProd_rpow _ _ hnn1 b]
      refine Finset.prod_congr rfl fun k' hk' => ?_
      rw [Finset.mem_filter, Finset.mem_range] at hk'
      exact (Real.finsetProd_rpow _ _ (fun s hs =>
        (T0Ref_pos_of_okBef G hd hCs hc0 hR1 hR_half hθ hrow.dart hm hu hok σ
          ((Finset.mem_Ico.1 hs).2.trans_le (batEnd_mono hc0 hR1 hθ (by omega) hm))).le) b).symm
    calc |Jm G d lam R θ a₀ x u h_cur σ *
            partP G d lam R θ a₀ x u (blkStart θ h_cur) (batEnd R θ m) σ| ^ b
        ≤ (CJ8 ^ (K + 1) * ∑ S ∈ (range h_cur).powerset,
            ∏ k' ∈ (range m).filter (fun k' => (batAt R θ k').blk ∈ insert h_cur S),
              ∏ s ∈ Ico (batEnd R θ k') (batEnd R θ (k' + 1)), T0Ref d G R θ a₀ x u s σ) ^ b :=
          Real.rpow_le_rpow (abs_nonneg _) hprod_le hb0.le
      _ = CJ8 ^ (((K + 1 : ℕ) : ℝ) * b) *
            |∑ S ∈ (range h_cur).powerset,
              ∏ k' ∈ (range m).filter (fun k' => (batAt R θ k').blk ∈ insert h_cur S),
                ∏ s ∈ Ico (batEnd R θ k') (batEnd R θ (k' + 1)), T0Ref d G R θ a₀ x u s σ| ^ b := by
          have hsnn : 0 ≤ ∑ S ∈ (range h_cur).powerset,
              ∏ k' ∈ (range m).filter (fun k' => (batAt R θ k').blk ∈ insert h_cur S),
                ∏ s ∈ Ico (batEnd R θ k') (batEnd R θ (k' + 1)), T0Ref d G R θ a₀ x u s σ :=
            Finset.sum_nonneg fun S _ => Finset.prod_nonneg fun k' hk' =>
              Finset.prod_nonneg fun s hs =>
                (T0Ref_pos_of_okBef G hd hCs hc0 hR1 hR_half hθ hrow.dart hm hu hok σ
                  ((Finset.mem_Ico.1 hs).2.trans_le
                    (batEnd_mono hc0 hR1 hθ
                      (by have := Finset.mem_range.1 (Finset.mem_filter.1 hk').1; omega) hm))).le
          rw [Real.mul_rpow (by positivity) hsnn, abs_of_nonneg hsnn,
            ← Real.rpow_natCast CJ8 (K + 1), ← Real.rpow_mul (by linarith)]
      _ ≤ CJ8 ^ (((K + 1 : ℕ) : ℝ) * b) *
            ((((range h_cur).powerset.card : ℝ) ^ (b - 1)) *
              ∑ S ∈ (range h_cur).powerset,
                |∏ k' ∈ (range m).filter (fun k' => (batAt R θ k').blk ∈ insert h_cur S),
                  ∏ s ∈ Ico (batEnd R θ k') (batEnd R θ (k' + 1)), T0Ref d G R θ a₀ x u s σ| ^ b) :=
          mul_le_mul_of_nonneg_left (rpow_abs_sum_le _ _ hb) (by positivity)
      _ ≤ CJ8 ^ (((K + 1 : ℕ) : ℝ) * b) * ((2 : ℝ) ^ K) ^ (b - 1) *
            ∑ S ∈ (range h_cur).powerset,
              ∏ k' ∈ (range m).filter (fun k' => (batAt R θ k').blk ∈ insert h_cur S),
                ∏ s ∈ Ico (batEnd R θ k') (batEnd R θ (k' + 1)), T0Ref d G R θ a₀ x u s σ ^ b := by
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h1 : (((range h_cur).powerset.card : ℝ) ^ (b - 1)) ≤ ((2 : ℝ) ^ K) ^ (b - 1) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hcard_pow (by linarith)
          rw [Finset.sum_congr rfl hterm_rpow]
          refine mul_le_mul_of_nonneg_right h1 (Finset.sum_nonneg fun S _ =>
            Finset.prod_nonneg fun k' hk' => Finset.prod_nonneg fun s hs => ?_)
          rw [Finset.mem_filter, Finset.mem_range] at hk'
          rw [Finset.mem_Ico] at hs
          exact Real.rpow_nonneg (T0Ref_pos_of_okBef G hd hCs hc0 hR1 hR_half hθ hrow.dart
            hm hu hok σ (hs.2.trans_le (batEnd_mono hc0 hR1 hθ (by omega) hm))).le b
  -- Swap sums and apply `subset_batch_T0_rpow_bound` to each subset `S`
  have hsum_le : ∑ u ∈ rtPre G a₀ x (batEnd R θ m), ((d : ℝ)⁻¹) ^ (batEnd R θ m) *
        (if okBef G d c0 W O R θ a₀ x u m then
          |Jm G d lam R θ a₀ x u h_cur σ *
            partP G d lam R θ a₀ x u (blkStart θ h_cur) (batEnd R θ m) σ| ^ b
        else 0) ≤
      CJ8 ^ (((K + 1 : ℕ) : ℝ) * b) * ((2 : ℝ) ^ K) ^ (b - 1) *
        ∑ S ∈ (range h_cur).powerset,
          ∑ u ∈ rtPre G a₀ x (batEnd R θ m), ((d : ℝ)⁻¹) ^ (batEnd R θ m) *
            (if okBef G d c0 W O R θ a₀ x u m then
              ∏ k' ∈ (range m).filter (fun k' => (batAt R θ k').blk ∈ insert h_cur S),
                ∏ s ∈ Ico (batEnd R θ k') (batEnd R θ (k' + 1)), T0Ref d G R θ a₀ x u s σ ^ b
            else 0) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu => ?_
    by_cases hok : okBef G d c0 W O R θ a₀ x u m
    · simp only [if_pos hok, ← Finset.mul_sum]
      have h1 := hpt u hu hok
      have hd_nn : 0 ≤ ((d : ℝ)⁻¹) ^ (batEnd R θ m) := by positivity
      calc ((d : ℝ)⁻¹) ^ (batEnd R θ m) *
            |Jm G d lam R θ a₀ x u h_cur σ *
              partP G d lam R θ a₀ x u (blkStart θ h_cur) (batEnd R θ m) σ| ^ b
          ≤ ((d : ℝ)⁻¹) ^ (batEnd R θ m) *
              (CJ8 ^ (((K + 1 : ℕ) : ℝ) * b) * ((2 : ℝ) ^ K) ^ (b - 1) *
                ∑ S ∈ (range h_cur).powerset,
                  ∏ k' ∈ (range m).filter (fun k' => (batAt R θ k').blk ∈ insert h_cur S),
                    ∏ s ∈ Ico (batEnd R θ k') (batEnd R θ (k' + 1)),
                      T0Ref d G R θ a₀ x u s σ ^ b) := mul_le_mul_of_nonneg_left h1 hd_nn
        _ = CJ8 ^ (((K + 1 : ℕ) : ℝ) * b) * ((2 : ℝ) ^ K) ^ (b - 1) *
              (((d : ℝ)⁻¹) ^ (batEnd R θ m) * ∑ S ∈ (range h_cur).powerset,
                ∏ k' ∈ (range m).filter (fun k' => (batAt R θ k').blk ∈ insert h_cur S),
                  ∏ s ∈ Ico (batEnd R θ k') (batEnd R θ (k' + 1)),
                    T0Ref d G R θ a₀ x u s σ ^ b) := by ring
    · simp [hok]
  have hcard_pow : ((range h_cur).powerset.card : ℝ) ≤ (2 : ℝ) ^ K := by
    rw [Finset.card_powerset, Finset.card_range]; push_cast
    exact pow_le_pow_right₀ (by norm_num) hh
  have hm_le : m ≤ K * nbMax c0 := hm.trans (nBat_le hc0 hR1 hθ)
  have hS_bd : ∑ S ∈ (range h_cur).powerset,
        ∑ u ∈ rtPre G a₀ x (batEnd R θ m), ((d : ℝ)⁻¹) ^ (batEnd R θ m) *
          (if okBef G d c0 W O R θ a₀ x u m then
            ∏ k' ∈ (range m).filter (fun k' => (batAt R θ k').blk ∈ insert h_cur S),
              ∏ s ∈ Ico (batEnd R θ k') (batEnd R θ (k' + 1)), T0Ref d G R θ a₀ x u s σ ^ b
          else 0) ≤
      (2 : ℝ) ^ K * Cbat ^ (K * nbMax c0) := by
    calc _ ≤ ∑ _S ∈ (range h_cur).powerset, Cbat ^ m :=
          Finset.sum_le_sum fun S _ =>
            subset_batch_T0_rpow_bound G hd hdeg hb0 hδ₀ hC9 hCs0 hCs hJ9_b hc0 hR1 hR_small hR_H
              hθ hrow.dart σ (fun k' => (batAt R θ k').blk ∈ insert h_cur S) m hm
      _ = ((range h_cur).powerset.card : ℝ) * Cbat ^ m := by simp
      _ ≤ (2 : ℝ) ^ K * Cbat ^ (K * nbMax c0) :=
          mul_le_mul hcard_pow (pow_le_pow_right₀ hCbat_ge hm_le) (by positivity) (by positivity)
  calc _ ≤ CJ8 ^ (((K + 1 : ℕ) : ℝ) * b) * ((2 : ℝ) ^ K) ^ (b - 1) *
          ((2 : ℝ) ^ K * Cbat ^ (K * nbMax c0)) :=
        hsum_le.trans (mul_le_mul_of_nonneg_left hS_bd (by positivity))
    _ = CJ8 ^ (((K + 1 : ℕ) : ℝ) * b) * (((2 : ℝ) ^ K) ^ (b - 1) * ((2 : ℝ) ^ K) ^ (1 : ℝ)) *
          Cbat ^ (K * nbMax c0) := by rw [Real.rpow_one]; ring
    _ = CJ8 ^ (((K + 1 : ℕ) : ℝ) * b) * ((2 : ℝ) ^ K) ^ b * Cbat ^ (K * nbMax c0) := by
        rw [← Real.rpow_add (by positivity : (0 : ℝ) < (2 : ℝ) ^ K), sub_add_cancel]

end moments

/-! ## Section 5: `hbField` support, tree-region geometry, length bounds, and path reduction -/

section tree_geom

open Classical

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma slotStep_slot {d : ℕ} (sl : Walks.SlotLabel G d) {y u : V} (h : G.Adj y u) :
    slotStep G d sl y (sl.slot y u) = u := by
  unfold slotStep
  have hex : ∃ u', G.Adj y u' ∧ sl.slot y u' = sl.slot y u := ⟨u, h, rfl⟩
  rw [dif_pos hex]
  exact sl.inj (Classical.choose_spec hex).1 h (Classical.choose_spec hex).2

private lemma wlab_pword {d : ℕ} (sl : Walks.SlotLabel G d) :
    ∀ (γ : List V) (r : V), γ.head? = some r → γ.IsChain G.Adj →
      wlab G d sl r (pword G d sl γ) = γ.getLastD r
  | [], _, hh, _ => by simp at hh
  | [a], r, hh, _ => by
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh; rfl
  | a :: b :: t, r, hh, hch => by
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    rw [List.isChain_cons_cons] at hch
    have h1 : pword G d sl (a :: b :: t) = sl.slot a b :: pword G d sl (b :: t) := rfl
    have h2 : wlab G d sl a (sl.slot a b :: pword G d sl (b :: t)) =
        wlab G d sl (slotStep G d sl a (sl.slot a b)) (pword G d sl (b :: t)) := rfl
    have h3 : (a :: b :: t).getLastD a = (b :: t).getLastD b := by
      rw [Walks.getLastD_eq_iff (List.cons_ne_nil a (b :: t)),
        List.getLast?_cons_of_ne_nil (List.cons_ne_nil b t),
        ← Walks.getLastD_eq_iff (List.cons_ne_nil b t)]
    rw [h1, h2, slotStep_slot G sl hch.1, h3]
    exact wlab_pword sl (b :: t) b rfl hch.2

private lemma mem_ipath_iff {I : Finset V} {r : V} {γ : List V} :
    γ ∈ ipath G I r ↔ γ.head? = some r ∧ γ.Nodup ∧ γ.IsChain G.Adj ∧ ∀ y ∈ γ, y ∈ I := by
  unfold ipath
  rw [Finset.mem_filter, Walks.mem_pfrom]
  tauto

private lemma hbField_eq_zero_of_not_mem {d : ℕ} (sl : Walks.SlotLabel G d) (P : HBProv d)
    (lam : V → ℝ) (I : Finset V) (r : V) (a0 : ℝ) (wv : V → ℝ) (σ : V → Bool) {ζ : V}
    (hζ : ζ ∉ I) : hbField G d sl P lam I r a0 wv σ ζ = 0 := by
  unfold hbField
  refine Finset.sum_eq_zero fun z hz => ?_
  exfalso
  rw [Finset.mem_filter] at hz
  obtain ⟨hzfree, hwlab⟩ := hz
  unfold freeS at hzfree
  rw [Finset.mem_image] at hzfree
  obtain ⟨γ, hγf, rfl⟩ := hzfree
  have hγ := (mem_ipath_iff G).1 (Finset.mem_filter.1 hγf).1
  have hne : γ ≠ [] := Walks.ne_nil_of_head hγ.1
  have hlast_eq : γ.getLastD r = ζ := by rw [← wlab_pword G sl γ r hγ.1 hγ.2.2.1, hwlab]
  have hlast_mem : γ.getLastD r ∈ γ :=
    List.mem_of_getLast? ((Walks.getLastD_eq_iff hne).1 rfl)
  exact hζ (hlast_eq ▸ hγ.2.2.2 _ hlast_mem)

private lemma list_first_mem (S : Finset V) :
    ∀ {l : List V}, (∃ z ∈ l, z ∈ S) →
      ∃ A z B, l = A ++ z :: B ∧ z ∈ S ∧ ∀ w ∈ A, w ∉ S
  | [], ⟨_, hz, _⟩ => absurd hz (by simp)
  | b :: rest, h => by
    by_cases hb : b ∈ S
    · exact ⟨[], b, rest, rfl, hb, by simp⟩
    · obtain ⟨z, hz, hzS⟩ := h
      have hz' : z ∈ rest := by
        rcases List.mem_cons.1 hz with rfl | h1
        · exact absurd hzS hb
        · exact h1
      obtain ⟨A, z', B, h1, h2, h3⟩ := list_first_mem S ⟨z, hz', hzS⟩
      refine ⟨b :: A, z', B, by simp [h1], h2, ?_⟩
      intro w hw
      rcases List.mem_cons.1 hw with rfl | hw'
      · exact hb
      · exact h3 w hw'

private lemma isChain_drop_aux {R : V → V → Prop} :
    ∀ {l : List V} (n : ℕ), l.IsChain R → (l.drop n).IsChain R
  | [], _, _ => by simp
  | l, 0, h => by simpa using h
  | _ :: rest, n + 1, h => isChain_drop_aux n h.tail

private lemma getLastD_eq_getElem {l : List V} (hne : l ≠ []) (dv : V) :
    l.getLastD dv = l[l.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos) := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne, Option.getD_some,
    List.getLast_eq_getElem]

private lemma mem_fwdPaths_iff {p v : V} {j : ℕ} {q : List V} :
    q ∈ SCLarge.fwdPaths G p v j ↔
      q.head? = some p ∧ q.Nodup ∧ q.IsChain G.Adj ∧ q.length = j + 2 ∧ q[1]? = some v := by
  unfold SCLarge.fwdPaths
  rw [Finset.mem_filter, Walks.mem_pfrom]
  tauto

private lemma fwdPaths_zero {p v : V} (hadj : G.Adj p v) : [p, v] ∈ SCLarge.fwdPaths G p v 0 := by
  rw [mem_fwdPaths_iff]
  exact ⟨rfl, List.nodup_cons.2 ⟨by simp [hadj.ne], List.nodup_singleton _⟩,
    List.isChain_cons_cons.2 ⟨hadj, List.isChain_singleton _⟩, rfl, rfl⟩

private lemma fwdPaths_getLast_ne_head {p v : V} {j : ℕ} {q : List V}
    (hq : q ∈ SCLarge.fwdPaths G p v j) : q.getLastD p ≠ p := by
  obtain ⟨hh, hnd, _, hlen, _⟩ := (mem_fwdPaths_iff G).1 hq
  have hne : q ≠ [] := Walks.ne_nil_of_head hh
  rw [getLastD_eq_getElem hne]
  have h0 : q[0]'(by omega) = p := by
    cases q with
    | nil => exact absurd rfl hne
    | cons a rest => simp at hh; exact hh
  intro heq
  rw [← h0] at heq
  have := (List.Nodup.getElem_inj_iff hnd).1 heq
  omega

private lemma fwdPaths_take {p v : V} {j i : ℕ} {q : List V}
    (hq : q ∈ SCLarge.fwdPaths G p v j) (hi : i ≤ j) :
    q.take (i + 2) ∈ SCLarge.fwdPaths G p v i := by
  obtain ⟨hh, hnd, hch, hlen, h1⟩ := (mem_fwdPaths_iff G).1 hq
  rw [mem_fwdPaths_iff]
  refine ⟨?_, hnd.take, hch.take (i + 2), by rw [List.length_take]; omega, ?_⟩
  · cases q with
    | nil => simp at hh
    | cons a rest => simpa using hh
  · rcases q with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp at hlen
    · simp at hlen
    · simpa using h1

private lemma fwdPaths_append {p v z : V} {j : ℕ} {q : List V}
    (hq : q ∈ SCLarge.fwdPaths G p v j) (hadj : G.Adj (q.getLastD p) z) (hz : z ∉ q) :
    q ++ [z] ∈ SCLarge.fwdPaths G p v (j + 1) := by
  obtain ⟨hh, hnd, hch, hlen, h1⟩ := (mem_fwdPaths_iff G).1 hq
  have hne : q ≠ [] := Walks.ne_nil_of_head hh
  rw [mem_fwdPaths_iff]
  refine ⟨by rw [List.head?_append_of_ne_nil _ hne]; exact hh,
    List.nodup_append.2 ⟨hnd, List.nodup_singleton _, fun w hw w' hw' => by
      simp at hw'; subst hw'; exact fun he => hz (he ▸ hw)⟩,
    List.isChain_append.2 ⟨hch, List.isChain_singleton _, fun a ha b hb => by
      simp at hb; subst hb
      have hlast : a = q.getLastD p := ((Walks.getLastD_eq_iff hne).2 ha).symm
      rwa [hlast]⟩,
    by simp [hlen],
    by rw [List.getElem?_append_left (by omega : 1 < q.length)]; exact h1⟩

private lemma fwdPaths_no_back_edge {p v z : V} {j i Dmax : ℕ} {q : List V}
    (hinj : ∀ j₁ ≤ Dmax, ∀ j₂ ≤ Dmax, ∀ q₁ ∈ SCLarge.fwdPaths G p v j₁,
      ∀ q₂ ∈ SCLarge.fwdPaths G p v j₂, q₁.getLastD p = q₂.getLastD p → q₁ = q₂)
    (hq : q ∈ SCLarge.fwdPaths G p v j) (hjD : j ≤ Dmax)
    (hadj : G.Adj (q.getLastD p) z) (hi1 : 1 ≤ i) (hij : i < j)
    (hz : z = q[i]'(by have := ((mem_fwdPaths_iff G).1 hq).2.2.2.1; omega)) : False := by
  obtain ⟨hh, hnd, hch, hlen, h1⟩ := (mem_fwdPaths_iff G).1 hq
  have hne : q ≠ [] := Walks.ne_nil_of_head hh
  have hγ1 : q.take (i + 2) ∈ SCLarge.fwdPaths G p v i := fwdPaths_take G hq (le_of_lt hij)
  set A := q.take (i + 1) with hA
  set B := q.drop (i + 1) with hB
  have hqAB : A ++ B = q := List.take_append_drop (i + 1) q
  have hAlen : A.length = i + 1 := by rw [hA, List.length_take, hlen]; omega
  have hBlen : B.length = j + 1 - i := by rw [hB, List.length_drop, hlen]; omega
  have hAne : A ≠ [] := by intro he; rw [he] at hAlen; simp at hAlen
  have hBne : B ≠ [] := by intro he; rw [he] at hBlen; simp at hBlen; omega
  have hndAB : A.Nodup ∧ B.Nodup ∧ ∀ a ∈ A, ∀ b ∈ B, a ≠ b := by
    rw [← List.nodup_append, hqAB]; exact hnd
  have hγ2_nd : (A ++ B.reverse).Nodup := by
    rw [List.nodup_append]
    exact ⟨hndAB.1, List.nodup_reverse.2 hndAB.2.1, fun a ha b hb =>
      hndAB.2.2 a ha b (List.mem_reverse.1 hb)⟩
  have hAlast : A.getLast? = some z := by
    rw [List.getLast?_eq_some_getLast hAne, List.getLast_eq_getElem]
    congr 1
    trans A[i]'(by omega)
    · congr 1; omega
    · simp [hA, hz]
  have hBrev_head : B.reverse.head? = some (q.getLastD p) := by
    rw [List.head?_reverse]
    have : B.getLast? = q.getLast? := by
      rw [← hqAB, List.getLast?_append_of_ne_nil _ hBne]
    rw [this, (Walks.getLastD_eq_iff hne).1 rfl]
  have hγ2_ch : (A ++ B.reverse).IsChain G.Adj := by
    rw [List.isChain_append]
    refine ⟨hch.take (i + 1),
      List.isChain_reverse.2 ((isChain_drop_aux (i + 1) hch).imp fun _ _ h => h.symm),
      fun a ha b hb => ?_⟩
    rw [hAlast] at ha; rw [hBrev_head] at hb
    injection ha with ha'; injection hb with hb'
    subst ha'; subst hb'
    exact hadj.symm
  have hγ2_head : (A ++ B.reverse).head? = some p := by
    rw [List.head?_append_of_ne_nil _ hAne]
    rcases q with _ | ⟨a, rest⟩
    · exact absurd rfl hne
    · simpa [hA] using hh
  have hγ2_idx1 : (A ++ B.reverse)[1]? = some v := by
    rw [List.getElem?_append_left (by omega : 1 < A.length)]
    rcases q with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp at hlen
    · simp at hlen
    · have htake2 : (a :: b :: rest).take (i + 1) = a :: b :: rest.take (i - 1) := by
        cases i with
        | zero => omega
        | succ m => simp
      rw [hA, htake2]; simpa using h1
  have hγ2 : A ++ B.reverse ∈ SCLarge.fwdPaths G p v j :=
    (mem_fwdPaths_iff G).2 ⟨hγ2_head, hγ2_nd, hγ2_ch, by simp [hAlen, hBlen]; omega, hγ2_idx1⟩
  have hlast1 : (q.take (i + 2)).getLastD p = q[i + 1]'(by omega) := by
    have hne1 : q.take (i + 2) ≠ [] := by
      intro he; have := congrArg List.length he; simp [hlen] at this
    rw [getLastD_eq_getElem hne1]
    simp [List.getElem_take, List.length_take, hlen, show min (i + 2) (j + 2) = i + 2 by omega]
  have hlast2 : (A ++ B.reverse).getLastD p = q[i + 1]'(by omega) := by
    have hne2 : A ++ B.reverse ≠ [] := by simp [hAne]
    rw [Walks.getLastD_eq_iff hne2, List.getLast?_append_of_ne_nil _ (by simp [hBne]),
      List.getLast?_reverse, hB, List.head?_drop, List.getElem?_eq_getElem (by omega)]
  have heq := hinj i (by omega) j hjD _ hγ1 _ hγ2 (by rw [hlast1, hlast2])
  have hlen_eq := congrArg List.length heq
  simp [hAlen, hBlen, hlen] at hlen_eq
  omega

private lemma fwdPaths_child_not_mem {d : ℕ} {O Inc : Finset V} {p v z : V} {j Dmax : ℕ}
    {q : List V} (hfwd : chkFwd G d O Inc p v Dmax) (hp : p ∈ Inc)
    (hq : q ∈ SCLarge.fwdPaths G p v j) (hjD : j ≤ Dmax)
    (hadj : G.Adj (q.getLastD p) z)
    (hne_pred : z ≠ q[j]'(by have := ((mem_fwdPaths_iff G).1 hq).2.2.2.1; omega)) : z ∉ q := by
  obtain ⟨hh, _, _, hlen, _⟩ := (mem_fwdPaths_iff G).1 hq
  have hne : q ≠ [] := Walks.ne_nil_of_head hh
  intro hz
  rw [List.mem_iff_getElem] at hz
  obtain ⟨i, hi, hzi⟩ := hz
  by_cases hi0 : i = 0
  · subst hi0
    have hq0 : q[0]'hi = p := by
      cases q with
      | nil => exact absurd rfl hne
      | cons a rest => simp at hh; exact hh
    have hzp : z = p := by rw [← hzi, hq0]
    by_cases hj0 : j = 0
    · subst hj0; exact hne_pred hzi.symm
    · exact (hfwd.2.2 j (by omega) hjD q hq).2.2 p hp (hzp ▸ hadj)
  · by_cases hij : i < j
    · exact fwdPaths_no_back_edge G hfwd.2.1 hq hjD hadj (by omega) hij hzi.symm
    · by_cases hijeq : i = j
      · subst hijeq; exact hne_pred hzi.symm
      · have hi_last : i = j + 1 := by omega
        subst hi_last
        have hqlast : q.getLastD p = q[j + 1]'hi := by
          rw [getLastD_eq_getElem hne]; congr 1; omega
        rw [hqlast, hzi] at hadj
        exact G.loopless.irrefl z hadj

private lemma fwdSet_adj_classify {p v : V} {D Dmax : ℕ} (hDD : D ≤ Dmax)
    (hinj : ∀ j₁ ≤ Dmax, ∀ j₂ ≤ Dmax, ∀ q₁ ∈ SCLarge.fwdPaths G p v j₁,
      ∀ q₂ ∈ SCLarge.fwdPaths G p v j₂, q₁.getLastD p = q₂.getLastD p → q₁ = q₂)
    {j₁ j₂ : ℕ} (hj₁ : j₁ < D) (hj₂ : j₂ < D)
    {q₁ q₂ : List V} (hq₁ : q₁ ∈ SCLarge.fwdPaths G p v j₁) (hq₂ : q₂ ∈ SCLarge.fwdPaths G p v j₂)
    (hadj : G.Adj (q₁.getLastD p) (q₂.getLastD p)) :
    q₂ = q₁ ++ [q₂.getLastD p] ∨ q₁ = q₂ ++ [q₁.getLastD p] := by
  by_cases hmem : q₂.getLastD p ∈ q₁
  · right
    rw [List.mem_iff_getElem] at hmem
    obtain ⟨i, hi, hqi⟩ := hmem
    have hlen₁ : q₁.length = j₁ + 2 := ((mem_fwdPaths_iff G).1 hq₁).2.2.2.1
    have hne₁ : q₁ ≠ [] := Walks.ne_nil_of_head ((mem_fwdPaths_iff G).1 hq₁).1
    have hi0 : i ≠ 0 := by
      intro h0; subst h0
      have hq10 : q₁[0]'hi = p := by
        cases q₁ with
        | nil => exact absurd rfl hne₁
        | cons a rest =>
          have := ((mem_fwdPaths_iff G).1 hq₁).1; simp at this; exact this
      exact fwdPaths_getLast_ne_head G hq₂ (by rw [← hqi, hq10])
    have hi_lt : i < j₁ + 1 := by
      by_contra hge
      have hieq : i = j₁ + 1 := by omega
      subst hieq
      have hlast1 : q₁.getLastD p = q₁[j₁ + 1]'hi := by
        rw [getLastD_eq_getElem hne₁]; congr 1; omega
      rw [hlast1, hqi] at hadj
      exact G.loopless.irrefl _ hadj
    have htake : q₁.take (i + 1) ∈ SCLarge.fwdPaths G p v (i - 1) := by
      have e : i - 1 + 2 = i + 1 := by omega
      rw [← e]; exact fwdPaths_take G hq₁ (by omega)
    have htake_last : (q₁.take (i + 1)).getLastD p = q₂.getLastD p := by
      have hnet : q₁.take (i + 1) ≠ [] := by
        intro he; have := congrArg List.length he
        rw [List.length_take, hlen₁, List.length_nil] at this; omega
      rw [getLastD_eq_getElem hnet]
      simp [List.getElem_take, List.length_take, hlen₁,
        show min (i + 1) (j₁ + 2) = i + 1 by omega, hqi]
    have hq2eq : q₂ = q₁.take (i + 1) :=
      hinj j₂ (by omega) (i - 1) (by omega) q₂ hq₂ _ htake htake_last.symm
    have hnotmem : q₁.getLastD p ∉ q₂ := by
      rw [hq2eq, List.mem_iff_getElem]
      rintro ⟨r, hr, hqr⟩
      have hlen_t : (q₁.take (i + 1)).length = i + 1 := by rw [List.length_take]; omega
      rw [List.getElem_take, getLastD_eq_getElem hne₁] at hqr
      have hnd₁ := ((mem_fwdPaths_iff G).1 hq₁).2.1
      have := (List.Nodup.getElem_inj_iff hnd₁).1 hqr
      omega
    have hj2_eq : j₂ = i - 1 := by
      have h1 := ((mem_fwdPaths_iff G).1 hq₂).2.2.2.1
      have h2 := ((mem_fwdPaths_iff G).1 htake).2.2.2.1
      rw [hq2eq] at h1; omega
    have happ : q₂ ++ [q₁.getLastD p] ∈ SCLarge.fwdPaths G p v (j₂ + 1) :=
      fwdPaths_append G hq₂ hadj.symm hnotmem
    have happ_last : (q₂ ++ [q₁.getLastD p]).getLastD p = q₁.getLastD p := by simp
    exact hinj j₁ (by omega) (j₂ + 1) (by omega) q₁ hq₁ _ happ happ_last.symm
  · left
    have happ : q₁ ++ [q₂.getLastD p] ∈ SCLarge.fwdPaths G p v (j₁ + 1) :=
      fwdPaths_append G hq₁ hadj hmem
    have happ_last : (q₁ ++ [q₂.getLastD p]).getLastD p = q₂.getLastD p := by simp
    exact hinj j₂ (by omega) (j₁ + 1) (by omega) q₂ hq₂ _ happ happ_last.symm

private def IsTree (I : Finset V) (r : V) : Prop :=
  r ∈ I ∧
  (∀ y ∈ I, ∃ γ ∈ ipath G I r, γ.getLastD r = y) ∧
  (∀ γ ∈ ipath G I r, ∀ γ' ∈ ipath G I r, γ.getLastD r = γ'.getLastD r → γ = γ')

private lemma isTree_to_treeReg {d : ℕ} {lamLo : ℝ} {lam : V → ℝ} {I : Finset V} {r : V}
    (hT : IsTree G I r) (hlam : SCCutsPre.LamOK d lamLo lam) : TreeReg G d lamLo lam I r :=
  ⟨hT.1, hT.2.1, hT.2.2, fun y _ => hlam y⟩

private lemma isTree_fwdSet {p v : V} {D Dmax : ℕ} (hadj : G.Adj p v)
    (hD1 : 1 ≤ D) (hDD : D ≤ Dmax)
    (hinj : ∀ j₁ ≤ Dmax, ∀ j₂ ≤ Dmax, ∀ q₁ ∈ SCLarge.fwdPaths G p v j₁,
      ∀ q₂ ∈ SCLarge.fwdPaths G p v j₂, q₁.getLastD p = q₂.getLastD p → q₁ = q₂) :
    IsTree G (fwdSet G p v D) v ∧
      ∀ γ ∈ ipath G (fwdSet G p v D) v, ∃ j < D, p :: γ ∈ SCLarge.fwdPaths G p v j := by
  have hv_mem : v ∈ fwdSet G p v D := by
    simp only [fwdSet, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    exact ⟨0, hD1, [p, v], fwdPaths_zero G hadj, rfl⟩
  have hpath_eq : ∀ γ ∈ ipath G (fwdSet G p v D) v,
      ∃ j < D, p :: γ ∈ SCLarge.fwdPaths G p v j := by
    intro γ hγ
    obtain ⟨hh, hnd, hch, hsub⟩ := (mem_ipath_iff G).1 hγ
    have hne : γ ≠ [] := Walks.ne_nil_of_head hh
    have hstep : ∀ i (hi : i < γ.length),
        ∃ j < D, p :: γ.take (i + 1) ∈ SCLarge.fwdPaths G p v j := by
      intro i
      induction i with
      | zero =>
        intro hi
        refine ⟨0, hD1, ?_⟩
        cases γ with
        | nil => exact absurd rfl hne
        | cons a rest => simp at hh; subst hh; simpa using fwdPaths_zero G hadj
      | succ m ih =>
        intro hi
        obtain ⟨jm, hjmD, hqm⟩ := ih (by omega)
        have hm1_mem : γ[m + 1]'hi ∈ fwdSet G p v D := hsub _ (List.getElem_mem hi)
        simp only [fwdSet, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hm1_mem
        obtain ⟨j', hj'D, q', hq', hq'last⟩ := hm1_mem
        have hqm_last : (p :: γ.take (m + 1)).getLastD p = γ[m]'(by omega) := by
          have hne_m : p :: γ.take (m + 1) ≠ [] := List.cons_ne_nil _ _
          rw [getLastD_eq_getElem hne_m]
          have hlt : (γ.take (m + 1)).length = m + 1 := by rw [List.length_take]; omega
          simp [hlt, List.getElem_take]
        have hadj_m : G.Adj ((p :: γ.take (m + 1)).getLastD p) (q'.getLastD p) := by
          rw [hqm_last, hq'last]
          exact List.isChain_iff_getElem.1 hch m hi
        rcases fwdSet_adj_classify G hDD hinj hjmD hj'D hqm hq' hadj_m with hcase | hcase
        · refine ⟨j', hj'D, ?_⟩
          have htake_eq : p :: γ.take (m + 2) = (p :: γ.take (m + 1)) ++ [q'.getLastD p] := by
            rw [hq'last, List.take_succ_eq_append_getElem hi]; simp
          rw [htake_eq, ← hcase]; exact hq'
        · exfalso
          cases m with
          | zero =>
            have h1 := ((mem_fwdPaths_iff G).1 hq').2.2.2.1
            have h2 := congrArg List.length hcase
            simp at h2; omega
          | succ m' =>
            have hq'_eq : q' = p :: γ.take (m' + 1) := by
              have hdrop := congrArg List.dropLast hcase
              rw [List.dropLast_concat] at hdrop
              have hdl : (p :: γ.take (m' + 2)).dropLast = p :: γ.take (m' + 1) := by
                have e : γ.take (m' + 2) = γ.take (m' + 1) ++ [γ[m' + 1]'(by omega)] :=
                  List.take_succ_eq_append_getElem (by omega)
                rw [e, ← List.cons_append, List.dropLast_concat]
              rw [hdl] at hdrop; exact hdrop.symm
            have hq'_last : q'.getLastD p = γ[m']'(by omega) := by
              rw [hq'_eq, getLastD_eq_getElem (List.cons_ne_nil _ _)]
              have hlt : (γ.take (m' + 1)).length = m' + 1 := by rw [List.length_take]; omega
              simp [hlt, List.getElem_take]
            have hcoll : γ[m']'(by omega) = γ[m' + 2]'hi := by rw [← hq'_last, hq'last]
            have := (List.Nodup.getElem_inj_iff hnd).1 hcoll
            omega
    obtain ⟨j, hjD, hq⟩ := hstep (γ.length - 1)
      (Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos)
    have htake_all : γ.take (γ.length - 1 + 1) = γ := by
      rw [Nat.sub_add_cancel (List.length_pos_of_ne_nil hne), List.take_length]
    rw [htake_all] at hq
    exact ⟨j, hjD, hq⟩
  refine ⟨⟨hv_mem, ?_, ?_⟩, hpath_eq⟩
  · intro y hy
    simp only [fwdSet, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hy
    obtain ⟨j, hjD, q, hq, hqlast⟩ := hy
    obtain ⟨hh, hnd, hch, hlen, h1⟩ := (mem_fwdPaths_iff G).1 hq
    rcases q with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp at hlen
    · simp at hlen
    · simp only [List.head?_cons, Option.some.injEq] at hh
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h1
      subst hh; subst h1
      refine ⟨b :: rest, (mem_ipath_iff G).2 ⟨rfl, hnd.of_cons, hch.tail, ?_⟩, ?_⟩
      · intro w hw
        rw [List.mem_iff_getElem] at hw
        obtain ⟨idx, hidx, rfl⟩ := hw
        have hidx_le : idx ≤ j := by simp only [List.length_cons] at hlen hidx; omega
        simp only [fwdSet, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
        refine ⟨idx, by omega, (a :: b :: rest).take (idx + 2),
          fwdPaths_take G hq hidx_le, ?_⟩
        have hnet : (a :: b :: rest).take (idx + 2) ≠ [] := by simp
        rw [getLastD_eq_getElem hnet]
        have hlt : ((a :: b :: rest).take (idx + 2)).length = idx + 2 := by
          rw [List.length_take, hlen]; omega
        trans ((a :: b :: rest).take (idx + 2))[idx + 1]'(by omega)
        · congr 1; omega
        · rw [List.getElem_take]; rfl
      · rw [← hqlast, Walks.getLastD_eq_iff (List.cons_ne_nil b rest),
          ← List.getLast?_cons_of_ne_nil (x := a) (List.cons_ne_nil b rest),
          ← Walks.getLastD_eq_iff (List.cons_ne_nil a _)]
  · intro γ hγ γ' hγ' hlast
    obtain ⟨j, hjD, hq⟩ := hpath_eq γ hγ
    obtain ⟨j', hj'D, hq'⟩ := hpath_eq γ' hγ'
    have hne : γ ≠ [] := Walks.ne_nil_of_head ((mem_ipath_iff G).1 hγ).1
    have hne' : γ' ≠ [] := Walks.ne_nil_of_head ((mem_ipath_iff G).1 hγ').1
    have hl1 : (p :: γ).getLastD p = γ.getLastD v := by
      rw [Walks.getLastD_eq_iff (List.cons_ne_nil _ _), List.getLast?_cons_of_ne_nil hne,
        ← Walks.getLastD_eq_iff hne]
    have hl2 : (p :: γ').getLastD p = γ'.getLastD v := by
      rw [Walks.getLastD_eq_iff (List.cons_ne_nil _ _), List.getLast?_cons_of_ne_nil hne',
        ← Walks.getLastD_eq_iff hne']
    have heq := hinj j (by omega) j' (by omega) (p :: γ) hq (p :: γ') hq' (by rw [hl1, hl2, hlast])
    exact (List.cons.inj heq).2

private lemma isTree_prune {I I' : Finset V} {r : V} (hT : IsTree G I r)
    (hsub : I' ⊆ I) (hr : r ∈ I')
    (hclosed : ∀ γ ∈ ipath G I r, γ.getLastD r ∈ I' → ∀ w ∈ γ, w ∈ I') :
    IsTree G I' r := by
  refine ⟨hr, ?_, ?_⟩
  · intro y hy
    obtain ⟨γ, hγ, hlast⟩ := hT.2.1 y (hsub hy)
    refine ⟨γ, ?_, hlast⟩
    have h1 := (mem_ipath_iff G).1 hγ
    exact (mem_ipath_iff G).2 ⟨h1.1, h1.2.1, h1.2.2.1, hclosed γ hγ (hlast.symm ▸ hy)⟩
  · intro γ hγ γ' hγ' hlast
    have lift : ∀ l ∈ ipath G I' r, l ∈ ipath G I r := fun l hl => by
      have h1 := (mem_ipath_iff G).1 hl
      exact (mem_ipath_iff G).2 ⟨h1.1, h1.2.1, h1.2.2.1, fun w hw => hsub (h1.2.2.2 w hw)⟩
    exact hT.2.2 γ (lift γ hγ) γ' (lift γ' hγ') hlast

private lemma isTree_glue {T₁ T₂ : Finset V} {r₁ p₂ v₂ : V}
    (hT1 : IsTree G T₁ r₁) (hT2 : IsTree G T₂ v₂) (hdisj : Disjoint T₁ T₂)
    (hp2 : p₂ ∈ T₁) (hadj : G.Adj p₂ v₂)
    (hbridge : ∀ y₁ ∈ T₁, ∀ y₂ ∈ T₂, G.Adj y₁ y₂ → y₁ = p₂ ∧ y₂ = v₂) :
    IsTree G (T₁ ∪ T₂) r₁ ∧
      ∀ γ ∈ ipath G (T₁ ∪ T₂) r₁,
        (γ ∈ ipath G T₁ r₁) ∨
        (∃ γ₁ γ₂, γ = γ₁ ++ γ₂ ∧ γ₁ ∈ ipath G T₁ r₁ ∧ γ₁.getLastD r₁ = p₂ ∧
          γ₂ ∈ ipath G T₂ v₂) := by
  have hclass : ∀ γ ∈ ipath G (T₁ ∪ T₂) r₁,
      (γ ∈ ipath G T₁ r₁) ∨
      (∃ γ₁ γ₂, γ = γ₁ ++ γ₂ ∧ γ₁ ∈ ipath G T₁ r₁ ∧ γ₁.getLastD r₁ = p₂ ∧
        γ₂ ∈ ipath G T₂ v₂) := by
    intro γ hγ
    obtain ⟨hh, hnd, hch, hsub⟩ := (mem_ipath_iff G).1 hγ
    by_cases hall : ∀ w ∈ γ, w ∈ T₁
    · left; exact (mem_ipath_iff G).2 ⟨hh, hnd, hch, hall⟩
    · right
      push Not at hall
      obtain ⟨w0, hw0, hw0_not⟩ := hall
      have hw0_T2 : w0 ∈ T₂ := by
        rcases Finset.mem_union.1 (hsub w0 hw0) with h1 | h2
        · exact absurd h1 hw0_not
        · exact h2
      obtain ⟨A, z, B, hγeq, hzT2, hA_notT2⟩ := list_first_mem T₂ ⟨w0, hw0, hw0_T2⟩
      have hA_T1 : ∀ w ∈ A, w ∈ T₁ := fun w hw => by
        have hwU := hsub w (by rw [hγeq]; exact List.mem_append_left _ hw)
        rcases Finset.mem_union.1 hwU with h1 | h2
        · exact h1
        · exact absurd h2 (hA_notT2 w hw)
      have hAne : A ≠ [] := by
        intro hAnil
        rw [hAnil, List.nil_append] at hγeq
        rw [hγeq] at hh
        simp only [List.head?_cons, Option.some.injEq] at hh
        subst hh
        exact Finset.disjoint_left.1 hdisj hT1.1 hzT2
      have hA_head : A.head? = some r₁ := by
        rwa [hγeq, List.head?_append_of_ne_nil _ hAne] at hh
      have hch_split := List.isChain_append.1 (hγeq ▸ hch)
      have hnd_split := List.nodup_append.1 (hγeq ▸ hnd)
      have hAlast_mem : A.getLastD r₁ ∈ A :=
        List.mem_of_getLast? ((Walks.getLastD_eq_iff hAne).1 rfl)
      have hAlast_adj : G.Adj (A.getLastD r₁) z :=
        hch_split.2.2 (A.getLastD r₁) ((Walks.getLastD_eq_iff hAne).1 rfl) z (by simp)
      obtain ⟨hAp2, hzv2⟩ := hbridge (A.getLastD r₁) (hA_T1 _ hAlast_mem) z hzT2 hAlast_adj
      have hB_T2 : ∀ w ∈ z :: B, w ∈ T₂ := by
        intro w hw
        by_contra hw_notT2
        have hw_T1 : w ∈ T₁ := by
          rcases Finset.mem_union.1 (hsub w (by rw [hγeq]; exact List.mem_append_right _ hw)) with h1 | h2
          · exact h1
          · exact absurd h2 hw_notT2
        obtain ⟨C, u, D, hzBeq, huT1, hC_notT1⟩ := list_first_mem T₁ ⟨w, hw, hw_T1⟩
        have hC_T2 : ∀ y ∈ C, y ∈ T₂ := fun y hy => by
          have hyU := hsub y (by rw [hγeq, hzBeq]; exact List.mem_append_right _ (List.mem_append_left _ hy))
          rcases Finset.mem_union.1 hyU with h1 | h2
          · exact absurd h1 (hC_notT1 y hy)
          · exact h2
        have hCne : C ≠ [] := by
          intro hCnil
          rw [hCnil, List.nil_append] at hzBeq
          have : z = u := (List.cons.inj hzBeq).1
          exact Finset.disjoint_left.1 hdisj (this ▸ huT1) hzT2
        have hchC := List.isChain_append.1 (hzBeq ▸ hch_split.2.1)
        have hClast_mem : C.getLastD z ∈ C :=
          List.mem_of_getLast? ((Walks.getLastD_eq_iff hCne).1 rfl)
        have hClast_adj : G.Adj (C.getLastD z) u :=
          hchC.2.2 (C.getLastD z) ((Walks.getLastD_eq_iff hCne).1 rfl) u (by simp)
        obtain ⟨hup2, _⟩ := hbridge u huT1 (C.getLastD z) (hC_T2 _ hClast_mem) hClast_adj.symm
        have hu_in_zB : u ∈ z :: B := by rw [hzBeq]; exact List.mem_append_right _ List.mem_cons_self
        exact hnd_split.2.2 (A.getLastD r₁) hAlast_mem u hu_in_zB (by rw [hAp2, hup2])
      refine ⟨A, z :: B, hγeq, (mem_ipath_iff G).2 ⟨hA_head, hnd_split.1, hch_split.1, hA_T1⟩,
        hAp2, (mem_ipath_iff G).2 ⟨by simp [hzv2], hnd_split.2.1, hch_split.2.1, hB_T2⟩⟩
  refine ⟨⟨Finset.mem_union_left _ hT1.1, ?_, ?_⟩, hclass⟩
  · intro y hy
    rcases Finset.mem_union.1 hy with hy1 | hy2
    · obtain ⟨γ, hγ, hlast⟩ := hT1.2.1 y hy1
      have h1 := (mem_ipath_iff G).1 hγ
      exact ⟨γ, (mem_ipath_iff G).2 ⟨h1.1, h1.2.1, h1.2.2.1,
        fun w hw => Finset.mem_union_left _ (h1.2.2.2 w hw)⟩, hlast⟩
    · obtain ⟨γ₁, hγ1, hlast1⟩ := hT1.2.1 p₂ hp2
      obtain ⟨γ₂, hγ2, hlast2⟩ := hT2.2.1 y hy2
      obtain ⟨hh1, hnd1, hch1, hsub1⟩ := (mem_ipath_iff G).1 hγ1
      obtain ⟨hh2, hnd2, hch2, hsub2⟩ := (mem_ipath_iff G).1 hγ2
      have hne1 : γ₁ ≠ [] := Walks.ne_nil_of_head hh1
      have hne2 : γ₂ ≠ [] := Walks.ne_nil_of_head hh2
      refine ⟨γ₁ ++ γ₂, (mem_ipath_iff G).2 ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · rwa [List.head?_append_of_ne_nil _ hne1]
      · exact List.nodup_append.2 ⟨hnd1, hnd2, fun a ha b hb he =>
          Finset.disjoint_left.1 hdisj (hsub1 a ha) (he ▸ hsub2 b hb)⟩
      · refine List.isChain_append.2 ⟨hch1, hch2, fun a ha b hb => ?_⟩
        have ha' : a = p₂ := by rw [← hlast1]; exact ((Walks.getLastD_eq_iff hne1).2 ha).symm
        have hb' : b = v₂ := by rw [hh2] at hb; exact (Option.some.inj hb).symm
        rw [ha', hb']; exact hadj
      · intro w hw
        rcases List.mem_append.1 hw with hw1 | hw2
        · exact Finset.mem_union_left _ (hsub1 w hw1)
        · exact Finset.mem_union_right _ (hsub2 w hw2)
      · rw [Walks.getLastD_eq_iff (by simp [hne1]), List.getLast?_append_of_ne_nil _ hne2,
          ← Walks.getLastD_eq_iff hne2]
        exact hlast2
  · intro γ hγ γ' hγ' hlast
    have hlast_mem_T1 : ∀ l ∈ ipath G T₁ r₁, l.getLastD r₁ ∈ T₁ := fun l hl => by
      have h1 := (mem_ipath_iff G).1 hl
      exact h1.2.2.2 _ (List.mem_of_getLast? ((Walks.getLastD_eq_iff (Walks.ne_nil_of_head h1.1)).1 rfl))
    have hlast_mem_T2 : ∀ l₁ l₂, l₁ ∈ ipath G T₁ r₁ → l₂ ∈ ipath G T₂ v₂ →
        (l₁ ++ l₂).getLastD r₁ = l₂.getLastD v₂ ∧ l₂.getLastD v₂ ∈ T₂ := fun l₁ l₂ hl1 hl2 => by
      have h1 := (mem_ipath_iff G).1 hl1
      have h2 := (mem_ipath_iff G).1 hl2
      have hne1 : l₁ ≠ [] := Walks.ne_nil_of_head h1.1
      have hne2 : l₂ ≠ [] := Walks.ne_nil_of_head h2.1
      refine ⟨?_, h2.2.2.2 _ (List.mem_of_getLast? ((Walks.getLastD_eq_iff hne2).1 rfl))⟩
      rw [Walks.getLastD_eq_iff (by simp [hne1]), List.getLast?_append_of_ne_nil _ hne2,
        ← Walks.getLastD_eq_iff hne2]
    rcases hclass γ hγ with h1 | ⟨γ₁, γ₂, rfl, h1, hl1, h2⟩ <;>
    rcases hclass γ' hγ' with h1' | ⟨γ₁', γ₂', rfl, h1', hl1', h2'⟩
    · exact hT1.2.2 γ h1 γ' h1' hlast
    · obtain ⟨hl', hm'⟩ := hlast_mem_T2 γ₁' γ₂' h1' h2'
      exfalso; exact Finset.disjoint_left.1 hdisj (hlast_mem_T1 γ h1) (by rw [hlast, hl']; exact hm')
    · obtain ⟨hl, hm⟩ := hlast_mem_T2 γ₁ γ₂ h1 h2
      exfalso; exact Finset.disjoint_left.1 hdisj (hlast_mem_T1 γ' h1') (by rw [← hlast, hl]; exact hm)
    · obtain ⟨hl, _⟩ := hlast_mem_T2 γ₁ γ₂ h1 h2
      obtain ⟨hl', _⟩ := hlast_mem_T2 γ₁' γ₂' h1' h2'
      rw [hT1.2.2 γ₁ h1 γ₁' h1' (by rw [hl1, hl1']),
        hT2.2.2 γ₂ h2 γ₂' h2' (by rw [← hl, ← hl', hlast])]

private lemma isTree_reroot_adj {I : Finset V} {r₁ r₂ : V}
    (hT : IsTree G I r₁) (hr₂ : r₂ ∈ I) (hadj : G.Adj r₁ r₂) : IsTree G I r₂ := by
  have h12 : [r₁, r₂] ∈ ipath G I r₁ :=
    (mem_ipath_iff G).2 ⟨rfl, List.nodup_cons.2 ⟨by simp [hadj.ne], List.nodup_singleton _⟩,
      List.isChain_cons_cons.2 ⟨hadj, List.isChain_singleton _⟩, by simp [hT.1, hr₂]⟩
  have hclass : ∀ γ ∈ ipath G I r₂,
      (r₁ ∉ γ ∧ r₁ :: γ ∈ ipath G I r₁ ∧ (r₁ :: γ).getLastD r₁ = γ.getLastD r₂) ∨
      (∃ γ₁, γ = r₂ :: γ₁ ∧ γ₁ ∈ ipath G I r₁ ∧ r₂ ∉ γ₁ ∧ γ₁.getLastD r₁ = γ.getLastD r₂) := by
    intro γ hγ
    obtain ⟨hh, hnd, hch, hsub⟩ := (mem_ipath_iff G).1 hγ
    have hne : γ ≠ [] := Walks.ne_nil_of_head hh
    by_cases hmem : r₁ ∈ γ
    · right
      obtain ⟨A, z, B, hγeq, hz, _⟩ :=
        list_first_mem ({r₁} : Finset V) ⟨r₁, hmem, Finset.mem_singleton_self r₁⟩
      have hzr1 : z = r₁ := Finset.mem_singleton.1 hz
      subst z
      have hAne : A ≠ [] := by
        intro h0; subst h0; simp at hγeq; rw [hγeq] at hh
        simp only [List.head?_cons, Option.some.injEq] at hh
        exact hadj.ne hh
      set γ₀ := A ++ [r₁] with hγ0
      have hγ0_pre : γ₀ <+: γ := ⟨B, by rw [hγeq, hγ0, List.append_assoc]; rfl⟩
      have hγ0_nd : γ₀.Nodup := hnd.sublist hγ0_pre.sublist
      have hγ0_ch : γ₀.IsChain G.Adj := by
        have h1 := List.isChain_append.1 (hγeq ▸ hch)
        refine List.isChain_append.2 ⟨h1.1, List.isChain_singleton _, fun a ha b hb => ?_⟩
        simp at hb; subst hb; exact h1.2.2 a ha r₁ (by simp)
      have hγ0_head : γ₀.head? = some r₂ := by
        cases hA : A with
        | nil => exact absurd hA hAne
        | cons a as => rw [hA] at hγeq; rw [hγeq] at hh; simpa [hγ0, hA] using hh
      have hγ0_rev : γ₀.reverse ∈ ipath G I r₁ := by
        rw [mem_ipath_iff]
        refine ⟨by rw [List.head?_reverse, hγ0, List.getLast?_concat],
          List.nodup_reverse.2 hγ0_nd,
          List.isChain_reverse.2 (hγ0_ch.imp fun _ _ h => h.symm),
          fun w hw => hsub w (hγ0_pre.subset (List.mem_reverse.1 hw))⟩
      have hγ0_rev_last : γ₀.reverse.getLastD r₁ = r₂ := by
        rw [Walks.getLastD_eq_iff (by simp [hγ0]), List.getLast?_reverse, hγ0_head]
      have heq := hT.2.2 γ₀.reverse hγ0_rev [r₁, r₂] h12 (by rw [hγ0_rev_last]; rfl)
      have hγ0_eq : γ₀ = [r₂, r₁] := by
        have := congrArg List.reverse heq; simpa using this
      have hA_eq : A = [r₂] := by
        have := congrArg List.dropLast hγ0_eq; simpa [hγ0] using this
      rw [hA_eq, List.singleton_append] at hγeq
      refine ⟨r₁ :: B, hγeq, ?_, ?_, ?_⟩
      · rw [hγeq] at hnd hch hsub
        exact (mem_ipath_iff G).2 ⟨rfl, hnd.of_cons, hch.tail,
          fun w hw => hsub w (List.mem_cons_of_mem _ hw)⟩
      · rw [hγeq] at hnd; exact (List.nodup_cons.1 hnd).1
      · rw [hγeq, Walks.getLastD_eq_iff (List.cons_ne_nil r₁ B),
          ← List.getLast?_cons_of_ne_nil (x := r₂) (List.cons_ne_nil r₁ B),
          ← Walks.getLastD_eq_iff (List.cons_ne_nil r₂ _)]
    · left
      refine ⟨hmem, (mem_ipath_iff G).2 ⟨rfl, List.nodup_cons.2 ⟨hmem, hnd⟩, ?_, ?_⟩, ?_⟩
      · cases γ with
        | nil => exact absurd rfl hne
        | cons a rest =>
          simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
          exact List.isChain_cons_cons.2 ⟨hadj, hch⟩
      · intro w hw
        rcases List.mem_cons.1 hw with rfl | hw'
        · exact hT.1
        · exact hsub w hw'
      · rw [Walks.getLastD_eq_iff (List.cons_ne_nil r₁ γ), List.getLast?_cons_of_ne_nil hne,
          ← Walks.getLastD_eq_iff hne]
  refine ⟨hr₂, ?_, ?_⟩
  · intro y hy
    obtain ⟨p, hp, hplast⟩ := hT.2.1 y hy
    obtain ⟨hh, hnd, hch, hsub⟩ := (mem_ipath_iff G).1 hp
    have hne : p ≠ [] := Walks.ne_nil_of_head hh
    by_cases hmem : r₂ ∈ p
    · obtain ⟨A, z, B, hpeq, hz, _⟩ :=
        list_first_mem ({r₂} : Finset V) ⟨r₂, hmem, Finset.mem_singleton_self r₂⟩
      have hzr2 : z = r₂ := Finset.mem_singleton.1 hz; subst z
      have hAne : A ≠ [] := by
        intro h0; subst h0; simp at hpeq; rw [hpeq] at hh
        simp only [List.head?_cons, Option.some.injEq] at hh
        exact hadj.ne hh.symm
      set p₀ := A ++ [r₂] with hp0
      have hp0_pre : p₀ <+: p := ⟨B, by rw [hpeq, hp0, List.append_assoc]; rfl⟩
      have hp0_mem : p₀ ∈ ipath G I r₁ := by
        rw [mem_ipath_iff]
        refine ⟨?_, hnd.sublist hp0_pre.sublist, ?_, fun w hw => hsub w (hp0_pre.subset hw)⟩
        · cases hA : A with
          | nil => exact absurd hA hAne
          | cons a as => rw [hA] at hpeq; rw [hpeq] at hh; simpa [hp0, hA] using hh
        · have h1 := List.isChain_append.1 (hpeq ▸ hch)
          refine List.isChain_append.2 ⟨h1.1, List.isChain_singleton _, fun a ha b hb => ?_⟩
          simp at hb; subst hb; exact h1.2.2 a ha r₂ (by simp)
      have hp0_eq : p₀ = [r₁, r₂] := hT.2.2 p₀ hp0_mem [r₁, r₂] h12 (by simp [hp0])
      have hA_eq : A = [r₁] := by
        have := congrArg List.dropLast hp0_eq; simpa [hp0] using this
      rw [hA_eq, List.singleton_append] at hpeq
      refine ⟨r₂ :: B, ?_, ?_⟩
      · rw [hpeq] at hnd hch hsub
        exact (mem_ipath_iff G).2 ⟨rfl, hnd.of_cons, hch.tail,
          fun w hw => hsub w (List.mem_cons_of_mem _ hw)⟩
      · rw [← hplast, hpeq, Walks.getLastD_eq_iff (List.cons_ne_nil r₂ B),
          ← List.getLast?_cons_of_ne_nil (x := r₁) (List.cons_ne_nil r₂ B),
          ← Walks.getLastD_eq_iff (List.cons_ne_nil r₁ _)]
    · refine ⟨r₂ :: p, (mem_ipath_iff G).2 ⟨rfl, List.nodup_cons.2 ⟨hmem, hnd⟩, ?_, ?_⟩, ?_⟩
      · cases p with
        | nil => exact absurd rfl hne
        | cons a rest =>
          simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
          exact List.isChain_cons_cons.2 ⟨hadj.symm, hch⟩
      · intro w hw
        rcases List.mem_cons.1 hw with rfl | hw'
        · exact hr₂
        · exact hsub w hw'
      · rw [← hplast, Walks.getLastD_eq_iff (List.cons_ne_nil r₂ p), List.getLast?_cons_of_ne_nil hne,
          ← Walks.getLastD_eq_iff hne]
  · intro γ hγ γ' hγ' hlast
    rcases hclass γ hγ with ⟨_, h1, hl1⟩ | ⟨γ₁, rfl, h1, hnr2, hl1⟩ <;>
    rcases hclass γ' hγ' with ⟨_, h2, hl2⟩ | ⟨γ₁', rfl, h2, hnr2', hl2⟩
    · exact (List.cons.inj (hT.2.2 (r₁ :: γ) h1 (r₁ :: γ') h2 (by rw [hl1, hl2, hlast]))).2
    · exfalso
      have heq := hT.2.2 (r₁ :: γ) h1 γ₁' h2 (by rw [hl1, hl2, hlast])
      have hr2_in : r₂ ∈ r₁ :: γ :=
        List.mem_cons_of_mem _ (List.mem_of_mem_head? ((mem_ipath_iff G).1 hγ).1)
      exact hnr2' (heq ▸ hr2_in)
    · exfalso
      have heq := hT.2.2 γ₁ h1 (r₁ :: γ') h2 (by rw [hl1, hl2, hlast])
      have hr2_in : r₂ ∈ r₁ :: γ' :=
        List.mem_cons_of_mem _ (List.mem_of_mem_head? ((mem_ipath_iff G).1 hγ').1)
      exact hnr2 (heq.symm ▸ hr2_in)
    · rw [hT.2.2 γ₁ h1 γ₁' h2 (by rw [hl1, hl2, hlast])]

private lemma isTree_reroot {I : Finset V} {r₁ r₂ : V}
    (hT : IsTree G I r₁) (hr₂ : r₂ ∈ I) : IsTree G I r₂ := by
  obtain ⟨p, hp, hplast⟩ := hT.2.1 r₂ hr₂
  obtain ⟨hh, _, hch, hsub⟩ := (mem_ipath_iff G).1 hp
  have haux : ∀ (l : List V) (a : V), l.head? = some a → l.IsChain G.Adj →
      (∀ w ∈ l, w ∈ I) → IsTree G I a → IsTree G I (l.getLastD a) := by
    intro l
    induction l with
    | nil => intro a hh; simp at hh
    | cons a rest ih =>
      intro a' hh hch' hsub' hTa
      simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
      cases rest with
      | nil => simpa using hTa
      | cons b rest' =>
        rw [List.isChain_cons_cons] at hch'
        have hbI : b ∈ I := hsub' b (List.mem_cons_of_mem _ List.mem_cons_self)
        have hTb := isTree_reroot_adj G hTa hbI hch'.1
        have hlast_eq : (a :: b :: rest').getLastD a = (b :: rest').getLastD b := by
          rw [Walks.getLastD_eq_iff (List.cons_ne_nil _ _),
            List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _),
            ← Walks.getLastD_eq_iff (List.cons_ne_nil _ _)]
        rw [hlast_eq]
        exact ih b rfl hch'.2 (fun w hw => hsub' w (List.mem_cons_of_mem _ hw)) hTb
  rw [← hplast]
  exact haux p r₁ hh hch hsub hT

private lemma fwdPaths_subtree_embed {d : ℕ} {O Inc : Finset V} {p' v' p_end v_end : V}
    {l' Dmax : ℕ} {α : List V}
    (hfwd : chkFwd G d O Inc p' v' Dmax) (hp' : p' ∈ Inc)
    (hα : α ∈ SCLarge.fwdPaths G p' v' l') (hl1 : 1 ≤ l')
    (hpend : p_end = α[l']'(by have := ((mem_fwdPaths_iff G).1 hα).2.2.2.1; omega))
    (hvend : v_end = α[l' + 1]'(by have := ((mem_fwdPaths_iff G).1 hα).2.2.2.1; omega)) :
    ∀ j, l' + j ≤ Dmax → ∀ r ∈ SCLarge.fwdPaths G p_end v_end j,
      α ++ r.drop 2 ∈ SCLarge.fwdPaths G p' v' (l' + j) ∧
        (α ++ r.drop 2).getLastD p' = r.getLastD p_end := by
  have hαlen : α.length = l' + 2 := ((mem_fwdPaths_iff G).1 hα).2.2.2.1
  have hαne : α ≠ [] := Walks.ne_nil_of_head ((mem_fwdPaths_iff G).1 hα).1
  have hαlast : α.getLastD p' = v_end := by
    rw [getLastD_eq_getElem hαne, hvend]; congr 1; omega
  intro j
  induction j with
  | zero =>
    intro hj r hr
    obtain ⟨hh, _, _, hlen, h1⟩ := (mem_fwdPaths_iff G).1 hr
    have hdrop : r.drop 2 = [] := List.drop_eq_nil_of_le (by omega)
    have hr_eq : r = [p_end, v_end] := by
      rcases r with _ | ⟨a, _ | ⟨b, rest⟩⟩
      · simp at hlen
      · simp at hlen
      · simp at hh h1 hlen; subst hh; subst h1; simp [hlen]
    rw [hdrop, List.append_nil]
    exact ⟨hα, by rw [hαlast, hr_eq]; rfl⟩
  | succ j ih =>
    intro hj r hr
    obtain ⟨hh, hnd, hch, hlen, _⟩ := (mem_fwdPaths_iff G).1 hr
    have hrne : r ≠ [] := Walks.ne_nil_of_head hh
    set r₀ := r.dropLast with hr0_def
    set z := r.getLast hrne with hz_def
    have hr_eq : r = r₀ ++ [z] := (List.dropLast_append_getLast hrne).symm
    have hr0_mem : r₀ ∈ SCLarge.fwdPaths G p_end v_end j := by
      have : r₀ = r.take (j + 2) := by rw [hr0_def, List.dropLast_eq_take, hlen]; rfl
      rw [this]; exact fwdPaths_take G hr (Nat.le_succ j)
    have hr0_len : r₀.length = j + 2 := ((mem_fwdPaths_iff G).1 hr0_mem).2.2.2.1
    have hr0_ne : r₀ ≠ [] := Walks.ne_nil_of_head ((mem_fwdPaths_iff G).1 hr0_mem).1
    have hch_s := List.isChain_append.1 (hr_eq ▸ hch)
    have hadj_z : G.Adj (r₀.getLastD p_end) z :=
      hch_s.2.2 (r₀.getLastD p_end) ((Walks.getLastD_eq_iff hr0_ne).1 rfl) z (by simp)
    have hz_not_r0 : z ∉ r₀ := by
      have hnd_s := List.nodup_append.1 (hr_eq ▸ hnd)
      intro hmem; exact hnd_s.2.2 z hmem z (by simp) rfl
    obtain ⟨hβ, hβlast⟩ := ih (by omega) r₀ hr0_mem
    set β := α ++ r₀.drop 2 with hβ_def
    have hβ_len : β.length = l' + j + 2 := ((mem_fwdPaths_iff G).1 hβ).2.2.2.1
    have hβ_pred_in_r0 : β[l' + j]'(by omega) ∈ r₀ := by
      cases j with
      | zero =>
        have hd0 : r₀.drop 2 = [] := List.drop_eq_nil_of_le (by omega)
        have hβ_eq : β = α := by simp [hβ_def, hd0]
        have : β[l' + 0]'(by omega) = p_end := by simp only [Nat.add_zero, hβ_eq, hpend]
        rw [this]; exact List.mem_of_mem_head? ((mem_fwdPaths_iff G).1 hr0_mem).1
      | succ j' =>
        by_cases hj'0 : j' = 0
        · subst hj'0
          have : β[l' + 1]'(by omega) = v_end := by
            simp only [hβ_def, List.getElem_append_left (by omega : l' + 1 < α.length), hvend]
          rw [this]
          have h1' := ((mem_fwdPaths_iff G).1 hr0_mem).2.2.2.2
          have : r₀[1]'(by omega) = v_end := by
            rw [List.getElem?_eq_getElem (by omega)] at h1'; exact Option.some.inj h1'
          rw [← this]; exact List.getElem_mem (by omega)
        · have hge : α.length ≤ l' + (j' + 1) := by omega
          have heq : β[l' + (j' + 1)]'(by omega) = r₀[j' + 1]'(by omega) := by
            simp only [hβ_def, List.getElem_append_right hge, List.getElem_drop]
            congr 1; omega
          rw [heq]; exact List.getElem_mem (by omega)
    have hne_pred : z ≠ β[l' + j]'(by omega) := fun he => hz_not_r0 (he ▸ hβ_pred_in_r0)
    have hz_not_β : z ∉ β :=
      fwdPaths_child_not_mem G hfwd hp' hβ (by omega) (hβlast.symm ▸ hadj_z) hne_pred
    have hdrop_eq : r.drop 2 = r₀.drop 2 ++ [z] := by
      rw [hr_eq, List.drop_append_of_le_length (by omega)]
    have hβz_eq : α ++ r.drop 2 = β ++ [z] := by rw [hdrop_eq, ← List.append_assoc]
    rw [hβz_eq]
    refine ⟨fwdPaths_append G hβ (hβlast.symm ▸ hadj_z) hz_not_β, ?_⟩
    rw [List.getLastD_concat, hr_eq, List.getLastD_concat]

private lemma mem_dropSub_iff {d : ℕ} {O Inc : Finset V} {p' v' p_end v_end : V}
    {l' T' Dmax : ℕ} {α q : List V}
    (hfwd : chkFwd G d O Inc p' v' Dmax) (hp' : p' ∈ Inc)
    (hl1 : 1 ≤ l') (hlT : l' < T') (hTD : T' ≤ Dmax)
    (hα : α ∈ SCLarge.fwdPaths G p' v' l')
    (hpend : p_end = α[l']'(by have := ((mem_fwdPaths_iff G).1 hα).2.2.2.1; omega))
    (hvend : v_end = α[l' + 1]'(by have := ((mem_fwdPaths_iff G).1 hα).2.2.2.1; omega))
    {m : ℕ} (hmT : m < T') (hq : q ∈ SCLarge.fwdPaths G p' v' m) :
    q.getLastD p' ∈ fwdSet G p_end v_end (T' - l') ↔ α <+: q := by
  have hαlen : α.length = l' + 2 := ((mem_fwdPaths_iff G).1 hα).2.2.2.1
  have hqlen : q.length = m + 2 := ((mem_fwdPaths_iff G).1 hq).2.2.2.1
  constructor
  · intro hy
    simp only [fwdSet, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hy
    obtain ⟨j, hj, r, hr, hrlast⟩ := hy
    obtain ⟨hmem, hlast⟩ := fwdPaths_subtree_embed G hfwd hp' hα hl1 hpend hvend j (by omega) r hr
    have hq_eq : q = α ++ r.drop 2 :=
      hfwd.2.1 m (by omega) (l' + j) (by omega) q hq _ hmem (by rw [hlast, hrlast])
    exact ⟨r.drop 2, hq_eq.symm⟩
  · rintro ⟨tail, hqeq⟩
    have hm_ge : l' ≤ m := by
      have := congrArg List.length hqeq; simp [hαlen, hqlen] at this; omega
    set r := q.drop l' with hr_def
    have hr_len : r.length = (m - l') + 2 := by
      simp [hr_def, List.length_drop, hqlen]; omega
    obtain ⟨_, hnd, hch, _, _⟩ := (mem_fwdPaths_iff G).1 hq
    have hr_head : r.head? = some p_end := by
      rw [hr_def, List.head?_drop, ← hqeq,
        List.getElem?_append_left (by omega : l' < α.length),
        List.getElem?_eq_getElem (by omega), hpend]
    have hr_idx1 : r[1]? = some v_end := by
      rw [hr_def, List.getElem?_drop, ← hqeq,
        List.getElem?_append_left (by omega : l' + 1 < α.length),
        List.getElem?_eq_getElem (by omega), hvend]
    have hr_mem : r ∈ SCLarge.fwdPaths G p_end v_end (m - l') :=
      (mem_fwdPaths_iff G).2 ⟨hr_head, hnd.sublist (List.drop_sublist _ _),
        isChain_drop_aux l' hch, hr_len, hr_idx1⟩
    have hr_last : r.getLastD p_end = q.getLastD p' := by
      have hne_r : r ≠ [] := Walks.ne_nil_of_head hr_head
      have hne_q : q ≠ [] := Walks.ne_nil_of_head ((mem_fwdPaths_iff G).1 hq).1
      rw [getLastD_eq_getElem hne_r, getLastD_eq_getElem hne_q]
      trans r[m - l' + 1]'(by omega)
      · congr 1; omega
      · simp only [hr_def, List.getElem_drop]; congr 1; omega
    simp only [fwdSet, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    exact ⟨m - l', by omega, r, hr_mem, hr_last⟩

/-- Retained-tree invariant at batch index `k' ≤ nBat R θ`, including path length bound. -/
private def RetInv {K NB : ℕ} (R : ℕ) (θ : RPar K NB) (a₀ x : V) (u : List V) (k' : ℕ) : Prop :=
  0 < k' →
    IsTree G (retInt G R θ a₀ x u k') x ∧
    (∀ s < batEnd R θ k', vtx x u s ∈ retInt G R θ a₀ x u k') ∧
    vtx x u (batEnd R θ k') ∉ retInt G R θ a₀ x u k' ∧
    (∀ y ∈ retInt G R θ a₀ x u k',
      G.Adj (vtx x u (batEnd R θ k')) y → y = prd a₀ u (batEnd R θ k')) ∧
    (∀ γ ∈ ipath G (retInt G R θ a₀ x u k') x, γ.length ≤ totLen θ + 3 * R)

private lemma isTree_bInt_of_retInv {d : ℕ} {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {O : Finset V} {W : V → ℝ} {a₀ x : V} (hadj0 : G.Adj a₀ x)
    {t m : ℕ} (hm : m < nBat R θ) (htm : (batAt R θ m).start ≤ t)
    {u : List V} (hu : u ∈ rtPre G a₀ x t)
    (hret : RetInv G R θ a₀ x u m)
    (hchk : chkAt G d c0 W O R θ a₀ x u m) :
    IsTree G (bInt G R θ a₀ x u m) x ∧
      ∀ γ ∈ ipath G (bInt G R θ a₀ x u m) x, γ.length ≤ totLen θ + 3 * R := by
  have hbm := batAt_bounds hc0 hR hθ hm
  obtain ⟨hh, hnd, hch, hulen, _⟩ := rtPre_props G hu
  have hadj_m : G.Adj (prd a₀ u (batAt R θ m).start) (vtx x u (batAt R θ m).start) :=
    rtPre_adj_prd_vtx G hadj0 hu htm
  have hFm_tree := isTree_fwdSet G hadj_m (by omega) hbm.2.2.2.1 hchk.2.2.2.1
  cases m with
  | zero =>
    have hs0 : (batAt R θ 0).start = 0 := by
      rw [← batEnd_lt R θ hm, batEnd_zero hc0 hR hθ]
    have hv0 : vtx x u (batAt R θ 0).start = x := by rw [hs0, vtx_zero_eq hh]
    have hb0 : bInt G R θ a₀ x u 0 =
        fwdSet G (prd a₀ u (batAt R θ 0).start) (vtx x u (batAt R θ 0).start) (batAt R θ 0).dep := by
      simp [bInt, retInt]
    rw [hb0]
    refine ⟨by convert hFm_tree.1 using 1; exact hv0.symm, fun γ hγ => ?_⟩
    obtain ⟨j, hjD, hq⟩ := hFm_tree.2 γ (by rw [congrArg (ipath G _) hv0]; exact hγ)
    have hqlen : (prd a₀ u (batAt R θ 0).start :: γ).length = j + 2 :=
      ((mem_fwdPaths_iff G).1 hq).2.2.2.1
    simp only [List.length_cons] at hqlen
    omega
  | succ m' =>
    have hIHm := hret (Nat.succ_pos m')
    set tm := (batAt R θ (m' + 1)).start with htm_def
    have htm_le_t : tm ≤ t := htm
    have htm_eq : batEnd R θ (m' + 1) = tm := batEnd_lt R θ hm
    rw [htm_eq] at hIHm
    set pm := prd a₀ u tm
    set vm := vtx x u tm
    set Fm := fwdSet G pm vm (batAt R θ (m' + 1)).dep
    set Retm := retInt G R θ a₀ x u (m' + 1)
    have hdisj : Disjoint Retm Fm := by
      rw [Finset.disjoint_left]
      intro y hyR hyF
      simp only [Fm, fwdSet, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hyF
      obtain ⟨j, hj, q, hq, hqlast⟩ := hyF
      cases j with
      | zero =>
        obtain ⟨hhq, _, _, hlenq, h1q⟩ := (mem_fwdPaths_iff G).1 hq
        have hy_eq : y = vm := by
          rcases q with _ | ⟨a, _ | ⟨b, rest⟩⟩
          · simp at hlenq
          · simp at hlenq
          · simp at hhq h1q hlenq; subst hhq; subst h1q; simpa [hlenq] using hqlast.symm
        exact hIHm.2.2.1 (hy_eq ▸ hyR)
      | succ j' =>
        have hnot := (hchk.2.2.2.2 (j' + 1) (by omega) (by omega) q hq).2.1
        rw [hqlast] at hnot
        exact hnot (Finset.mem_insert_of_mem hyR)
    have hpos_tm : 0 < tm := by
      have h0 : 0 < nBat R θ := by omega
      have hb0 := (batAt_bounds hc0 hR hθ h0).1
      have hle := batEnd_mono hc0 hR hθ (by omega : 1 ≤ m' + 1) (by omega)
      rw [batEnd_succ hc0 hR hθ h0, htm_eq] at hle; omega
    have hpm_ret : pm ∈ Retm := by
      have heq : pm = vtx x u (tm - 1) := by
        show prd a₀ u tm = vtx x u (tm - 1)
        rw [prd_eq_getElem hpos_tm (by omega), vtx_eq_getElem (by omega)]
      exact heq ▸ hIHm.2.1 (tm - 1) (by omega)
    have hbridge : ∀ y₁ ∈ Retm, ∀ y₂ ∈ Fm, G.Adj y₁ y₂ → y₁ = pm ∧ y₂ = vm := by
      intro y₁ hy₁ y₂ hy₂ hadj12
      simp only [Fm, fwdSet, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hy₂
      obtain ⟨j, hj, q, hq, hqlast⟩ := hy₂
      cases j with
      | zero =>
        obtain ⟨hhq, _, _, hlenq, h1q⟩ := (mem_fwdPaths_iff G).1 hq
        have hy2eq : y₂ = vm := by
          rcases q with _ | ⟨a, _ | ⟨b, rest⟩⟩
          · simp at hlenq
          · simp at hlenq
          · simp at hhq h1q hlenq; subst hhq; subst h1q; simpa [hlenq] using hqlast.symm
        exact ⟨hIHm.2.2.2.1 y₁ hy₁ (hy2eq ▸ hadj12.symm), hy2eq⟩
      | succ j' =>
        exfalso
        have hno := (hchk.2.2.2.2 (j' + 1) (by omega) (by omega) q hq).2.2 y₁
          (Finset.mem_insert_of_mem hy₁)
        exact hno (hqlast.symm ▸ hadj12.symm)
    have hglue := isTree_glue G hIHm.1 hFm_tree.1 hdisj hpm_ret hadj_m hbridge
    refine ⟨hglue.1, fun γ hγ => ?_⟩
    rcases hglue.2 γ hγ with h1 | ⟨γ₁, γ₂, rfl, h1, hl1, h2⟩
    · exact hIHm.2.2.2.2 γ h1
    · have htake_mem : u.take tm ∈ ipath G Retm x := by
        rw [mem_ipath_iff]
        refine ⟨by rw [List.head?_take, if_neg (by omega)]; exact hh, hnd.take, hch.take tm, ?_⟩
        intro z hz
        rw [List.mem_iff_getElem] at hz
        obtain ⟨r, hr, rfl⟩ := hz
        have hrlt : r < tm := by rw [List.length_take] at hr; omega
        rw [List.getElem_take, ← vtx_eq_getElem (by omega : r < u.length)]
        exact hIHm.2.1 r hrlt
      have htake_last : (u.take tm).getLastD x = pm := by
        have hnet : u.take tm ≠ [] := by
          intro he; have := congrArg List.length he
          rw [List.length_take, hulen, List.length_nil] at this; omega
        rw [getLastD_eq_getElem hnet]
        have hlt : (u.take tm).length = tm := by rw [List.length_take]; omega
        trans (u.take tm)[tm - 1]'(by omega)
        · congr 1; omega
        · rw [List.getElem_take]; show u[tm - 1] = prd a₀ u tm
          rw [prd_eq_getElem hpos_tm (by omega)]
      have hγ1_eq : γ₁ = u.take tm := hIHm.1.2.2 γ₁ h1 _ htake_mem (by rw [hl1, htake_last])
      obtain ⟨j₂, hj2D, hq2⟩ := hFm_tree.2 γ₂ h2
      have hq2len : (pm :: γ₂).length = j₂ + 2 := ((mem_fwdPaths_iff G).1 hq2).2.2.2.1
      have htm_tot : tm ≤ totLen θ := by
        rw [← htm_eq]; exact batEnd_le_totLen hc0 hR hθ (by omega)
      rw [List.length_append, hγ1_eq, List.length_take]
      simp only [List.length_cons] at hq2len
      omega

private lemma okBef_retInv_ind {d : ℕ} {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {O : Finset V} {W : V → ℝ} {a₀ x : V} (hadj0 : G.Adj a₀ x)
    {t k : ℕ} (hk : k ≤ nBat R θ) (ht : batEnd R θ k ≤ t)
    {u : List V} (hu : u ∈ rtPre G a₀ x t)
    (hok : okBef G d c0 W O R θ a₀ x u k) :
    ∀ k' ≤ k, RetInv G R θ a₀ x u k' := by
  intro k' hk'
  induction k' with
  | zero => intro h0; exact absurd h0 (Nat.lt_irrefl 0)
  | succ m ih =>
    have hIHm := ih (by omega)
    have hmlt : m < nBat R θ := by omega
    have hbm := batAt_bounds hc0 hR hθ hmlt
    obtain ⟨hh, _, _, hulen, _⟩ := rtPre_props G hu
    set tm := (batAt R θ m).start with htm
    set lm := (batAt R θ m).len with hlm
    set Tm := (batAt R θ m).dep with hTm
    set pm := prd a₀ u tm with hpm
    set vm := vtx x u tm with hvm
    set p_end := prd a₀ u (tm + lm) with hpend_def
    set v_end := vtx x u (tm + lm) with hvend_def
    set Fm := fwdSet G pm vm Tm with hFm
    set Dm := fwdSet G p_end v_end (Tm - lm) with hDm
    set Retm := retInt G R θ a₀ x u m with hRetm
    have hsucc_start : batEnd R θ (m + 1) = tm + lm := batEnd_succ hc0 hR hθ hmlt
    have htm_le : tm + lm ≤ t := by
      rw [← hsucc_start]; exact (batEnd_mono hc0 hR hθ hk' hk).trans ht
    have hchkm_all := hok m (by omega)
    have hchkm := hchkm_all.2.2
    obtain ⟨hBm, hBm_len⟩ := isTree_bInt_of_retInv G hc0 hR hθ hadj0 hmlt (by omega) hu hIHm hchkm_all
    have hpm_inc : pm ∈ insert a₀ Retm := by
      rw [hpm, htm, ← batEnd_lt R θ hmlt]
      exact prd_mem_inc G hc0 hR hθ hadj0 (by omega) (by rw [batEnd_lt R θ hmlt]; omega) hu
    set α := routeSeg a₀ u tm lm with hα_def
    have hα : α ∈ SCLarge.fwdPaths G pm vm lm := routeSeg_mem_fwdPaths G hadj0 hu htm_le
    have hαlen : α.length = lm + 2 := routeSeg_length hulen htm_le
    have hpend_eq : p_end = α[lm]'(by omega) := by
      change prd a₀ u (tm + lm) = (routeSeg a₀ u tm lm)[lm]'(by rw [← hα_def]; omega)
      rw [routeSeg_getElem (x := x) hulen htm_le (by rw [← hα_def]; omega),
        if_neg (by omega), prd_eq_getElem (by omega) (by omega), vtx_eq_getElem (by omega)]
    have hvend_eq : v_end = α[lm + 1]'(by omega) := by
      change vtx x u (tm + lm) = (routeSeg a₀ u tm lm)[lm + 1]'(by rw [← hα_def]; omega)
      rw [routeSeg_getElem (x := x) hulen htm_le (by rw [← hα_def]; omega)]
      simp
    have hDm_disj_Retm : Disjoint Dm Retm := by
      rw [Finset.disjoint_left]
      intro y hyD hyR
      simp only [hDm, fwdSet, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hyD
      obtain ⟨j, hj, r, hr, hrlast⟩ := hyD
      obtain ⟨hmem, hlast⟩ := fwdPaths_subtree_embed G hchkm hpm_inc hα hbm.1
        hpend_eq hvend_eq j (by omega) r hr
      have hnot := (hchkm.2.2 (lm + j) (by omega) (by omega) _ hmem).2.1
      rw [hlast, hrlast] at hnot
      exact hnot (Finset.mem_insert_of_mem hyR)
    have hRetm1_eq : retInt G R θ a₀ x u (m + 1) = bInt G R θ a₀ x u m \ Dm := by
      have hstep : retInt G R θ a₀ x u (m + 1) = Retm ∪ (Fm \ Dm) := by
        unfold retInt
        rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]; rfl
      rw [hstep, bInt]
      ext y; simp only [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro (hyR | ⟨hyF, hyD⟩)
        · exact ⟨Or.inl hyR, fun h => Finset.disjoint_left.1 hDm_disj_Retm h hyR⟩
        · exact ⟨Or.inr hyF, hyD⟩
      · rintro ⟨hyR | hyF, hyD⟩
        · exact Or.inl hyR
        · exact Or.inr ⟨hyF, hyD⟩
    have hadj_m : G.Adj pm vm := rtPre_adj_prd_vtx G hadj0 hu (by omega)
    have hFm_tree := isTree_fwdSet G hadj_m (by omega) hbm.2.2.2.1 hchkm.2.1
    have hpath_bInt_m : ∀ γ ∈ ipath G (bInt G R θ a₀ x u m) x,
        (γ ∈ ipath G Retm x) ∨
        (∃ γ₂, γ₂ <:+ γ ∧ γ₂ ∈ ipath G Fm vm ∧ (∀ w ∈ γ, w ∈ Dm → w ∈ γ₂)) := by
      intro γ hγ
      cases m with
      | zero =>
        right
        have hs0 : tm = 0 := by rw [htm, ← batEnd_lt R θ hmlt, batEnd_zero hc0 hR hθ]
        have hv0 : vm = x := by rw [hvm, hs0, vtx_zero_eq hh]
        have hb0 : bInt G R θ a₀ x u 0 = Fm := by
          rw [hFm]; unfold bInt; simp [retInt, hpm, hvm, hTm, htm]
        rw [hb0, ← hv0] at hγ
        exact ⟨γ, List.suffix_refl γ, hγ, fun w hw _ => hw⟩
      | succ m' =>
        have hIHm' := hIHm (Nat.succ_pos m')
        rw [batEnd_lt R θ hmlt] at hIHm'
        have hdisj : Disjoint Retm Fm := by
          rw [Finset.disjoint_left]
          intro y hyR hyF
          simp only [hFm, fwdSet, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hyF
          obtain ⟨j, hj, q, hq, hqlast⟩ := hyF
          cases j with
          | zero =>
            obtain ⟨hhq, _, _, hlenq, h1q⟩ := (mem_fwdPaths_iff G).1 hq
            have hy_eq : y = vm := by
              rcases q with _ | ⟨a, _ | ⟨b, rest⟩⟩
              · simp at hlenq
              · simp at hlenq
              · simp at hhq h1q hlenq; subst hhq; subst h1q; simpa [hlenq] using hqlast.symm
            exact hIHm'.2.2.1 (by rw [← htm, ← hvm, ← hy_eq]; exact hyR)
          | succ j' =>
            have hnot := (hchkm.2.2 (j' + 1) (by omega) (by omega) q hq).2.1
            rw [hqlast] at hnot
            exact hnot (Finset.mem_insert_of_mem hyR)
        have hbridge : ∀ y₁ ∈ Retm, ∀ y₂ ∈ Fm, G.Adj y₁ y₂ → y₁ = pm ∧ y₂ = vm := by
          intro y₁ hy₁ y₂ hy₂ hadj12
          simp only [hFm, fwdSet, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hy₂
          obtain ⟨j, hj, q, hq, hqlast⟩ := hy₂
          cases j with
          | zero =>
            obtain ⟨hhq, _, _, hlenq, h1q⟩ := (mem_fwdPaths_iff G).1 hq
            have hy2eq : y₂ = vm := by
              rcases q with _ | ⟨a, _ | ⟨b, rest⟩⟩
              · simp at hlenq
              · simp at hlenq
              · simp at hhq h1q hlenq; subst hhq; subst h1q; simpa [hlenq] using hqlast.symm
            exact ⟨hIHm'.2.2.2.1 y₁ hy₁ (by rw [← htm, ← hvm, ← hy2eq]; exact hadj12.symm), hy2eq⟩
          | succ j' =>
            exfalso
            have hno := (hchkm.2.2 (j' + 1) (by omega) (by omega) q hq).2.2 y₁
              (Finset.mem_insert_of_mem hy₁)
            exact hno (hqlast.symm ▸ hadj12.symm)
        have hpos_tm : 0 < tm := by
          have h0 : 0 < nBat R θ := by omega
          have hb0 := (batAt_bounds hc0 hR hθ h0).1
          have hle := batEnd_mono hc0 hR hθ (by omega : 1 ≤ m' + 1) (by omega)
          rw [batEnd_succ hc0 hR hθ h0, batEnd_lt R θ hmlt] at hle; omega
        have hpm_ret : pm ∈ Retm := by
          have hpm_vtx : pm = vtx x u (tm - 1) := by
            rw [hpm, prd_eq_getElem hpos_tm (by omega), vtx_eq_getElem (by omega)]
          exact hpm_vtx ▸ hIHm'.2.1 (tm - 1) (by omega)
        have hglue := (isTree_glue G hIHm'.1 hFm_tree.1 hdisj hpm_ret hadj_m hbridge).2 γ hγ
        rcases hglue with h1 | ⟨γ₁, γ₂, hγeq, h1, _, h2⟩
        · exact Or.inl h1
        · right
          refine ⟨γ₂, ⟨γ₁, hγeq.symm⟩, h2, fun w hw hwD => ?_⟩
          rw [hγeq] at hw
          rcases List.mem_append.1 hw with hw1 | hw2
          · exact absurd (((mem_ipath_iff G).1 h1).2.2.2 w hw1)
              (Finset.disjoint_left.1 hDm_disj_Retm hwD)
          · exact hw2
    have hx_not_Dm : x ∉ Dm := by
      cases m with
      | zero =>
        have hs0 : tm = 0 := by rw [htm, ← batEnd_lt R θ hmlt, batEnd_zero hc0 hR hθ]
        have hv0 : vm = x := by rw [hvm, hs0, vtx_zero_eq hh]
        have h0 : [pm, vm] ∈ SCLarge.fwdPaths G pm vm 0 := fwdPaths_zero G hadj_m
        have heq := mem_dropSub_iff G hchkm hpm_inc hbm.1 (by omega) hbm.2.2.2.1 hα
          hpend_eq hvend_eq (by omega : 0 < Tm) h0
        have hx_last : ([pm, vm] : List V).getLastD pm = x := by simp [hv0]
        rw [hx_last] at heq; rw [heq]
        rintro ⟨tl, htl⟩
        have := congrArg List.length htl
        simp [hαlen] at this; omega
      | succ m' =>
        have hxR : x ∈ Retm := (hIHm (Nat.succ_pos m')).1.1
        exact fun hxD => Finset.disjoint_left.1 hDm_disj_Retm hxD hxR
    have hRetm1_tree : IsTree G (retInt G R θ a₀ x u (m + 1)) x := by
      rw [hRetm1_eq]
      refine isTree_prune G hBm Finset.sdiff_subset (Finset.mem_sdiff.2 ⟨hBm.1, hx_not_Dm⟩) ?_
      intro γ hγ hlast_mem w hw
      have hsub_Bm := ((mem_ipath_iff G).1 hγ).2.2.2 w hw
      refine Finset.mem_sdiff.2 ⟨hsub_Bm, fun hwD => ?_⟩
      have hlast_notD : γ.getLastD x ∉ Dm := (Finset.mem_sdiff.1 hlast_mem).2
      rcases hpath_bInt_m γ hγ with h1 | ⟨γ₂, ⟨γ₁, hγeq⟩, hγ2, hw_in⟩
      · exact Finset.disjoint_left.1 hDm_disj_Retm hwD (((mem_ipath_iff G).1 h1).2.2.2 w hw)
      · have hw2 : w ∈ γ₂ := hw_in w hw hwD
        obtain ⟨j₂, hj2T, hq2⟩ := hFm_tree.2 γ₂ hγ2
        have hγ2_ne : γ₂ ≠ [] := Walks.ne_nil_of_head ((mem_ipath_iff G).1 hγ2).1
        have hlast_eq : (pm :: γ₂).getLastD pm = γ.getLastD x := by
          have hne_γ : γ ≠ [] := Walks.ne_nil_of_head ((mem_ipath_iff G).1 hγ).1
          rw [Walks.getLastD_eq_iff (List.cons_ne_nil _ _), List.getLast?_cons_of_ne_nil hγ2_ne,
            ← List.getLast?_append_of_ne_nil γ₁ hγ2_ne, hγeq, ← Walks.getLastD_eq_iff hne_γ]
        rw [List.mem_iff_getElem] at hw2
        obtain ⟨idx, hidx, rfl⟩ := hw2
        have hq2len : (pm :: γ₂).length = j₂ + 2 := ((mem_fwdPaths_iff G).1 hq2).2.2.2.1
        have hpre_q : (pm :: γ₂).take (idx + 2) ∈ SCLarge.fwdPaths G pm vm idx :=
          fwdPaths_take G hq2 (by simp at hq2len; omega)
        have hpre_last : ((pm :: γ₂).take (idx + 2)).getLastD pm = γ₂[idx]'hidx := by
          have hnet : (pm :: γ₂).take (idx + 2) ≠ [] := by simp
          rw [getLastD_eq_getElem hnet]
          have hlt : ((pm :: γ₂).take (idx + 2)).length = idx + 2 := by
            rw [List.length_take]; simp; omega
          trans ((pm :: γ₂).take (idx + 2))[idx + 1]'(by omega)
          · congr 1; omega
          · rw [List.getElem_take]; rfl
        have hα_pre_w : α <+: (pm :: γ₂).take (idx + 2) :=
          (mem_dropSub_iff G hchkm hpm_inc hbm.1 (by omega) hbm.2.2.2.1 hα
            hpend_eq hvend_eq (by simp at hq2len; omega) hpre_q).1 (hpre_last.symm ▸ hwD)
        have hα_pre_end : α <+: pm :: γ₂ := hα_pre_w.trans (List.take_prefix _ _)
        have hend_D : (pm :: γ₂).getLastD pm ∈ Dm :=
          (mem_dropSub_iff G hchkm hpm_inc hbm.1 (by omega) hbm.2.2.2.1 hα
            hpend_eq hvend_eq hj2T hq2).2 hα_pre_end
        exact hlast_notD (hlast_eq ▸ hend_D)
    have hRetm1_vtx : ∀ s < batEnd R θ (m + 1), vtx x u s ∈ retInt G R θ a₀ x u (m + 1) := by
      intro s hs
      rw [hsucc_start] at hs
      by_cases hsm : s < tm
      · have hmpos : 0 < m := by
          cases m with
          | zero =>
            have hs0 : tm = 0 := by rw [htm, ← batEnd_lt R θ hmlt, batEnd_zero hc0 hR hθ]
            omega
          | succ m' => exact Nat.succ_pos m'
        have hmem := (hIHm hmpos).2.1 s (by rw [batEnd_lt R θ hmlt]; exact hsm)
        rw [hRetm1_eq]
        exact Finset.mem_sdiff.2 ⟨Finset.mem_union_left _ hmem,
          fun hD => Finset.disjoint_left.1 hDm_disj_Retm hD hmem⟩
      · have hq_s : α.take (s - tm + 2) ∈ SCLarge.fwdPaths G pm vm (s - tm) :=
          fwdPaths_take G hα (by omega)
        have hq_last : (α.take (s - tm + 2)).getLastD pm = vtx x u s := by
          have hnet : α.take (s - tm + 2) ≠ [] := by
            intro he; have := congrArg List.length he
            rw [List.length_take, hαlen, List.length_nil] at this; omega
          rw [getLastD_eq_getElem hnet]
          have hlt : (α.take (s - tm + 2)).length = s - tm + 2 := by
            rw [List.length_take, hαlen]; omega
          trans (α.take (s - tm + 2))[s - tm + 1]'(by omega)
          · congr 1; omega
          · rw [List.getElem_take]
            change (routeSeg a₀ u tm lm)[s - tm + 1]'(by rw [← hα_def]; omega) = vtx x u s
            rw [routeSeg_getElem (x := x) hulen htm_le (by rw [← hα_def]; omega)]
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
            congr 1; omega
        have hmemF : vtx x u s ∈ Fm := by
          simp only [hFm, fwdSet, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
          exact ⟨s - tm, by omega, α.take (s - tm + 2), hq_s, hq_last⟩
        have hnotD : vtx x u s ∉ Dm := by
          rw [← hq_last, mem_dropSub_iff G hchkm hpm_inc hbm.1 (by omega) hbm.2.2.2.1 hα
            hpend_eq hvend_eq (by omega) hq_s]
          rintro ⟨tl, htl⟩
          have h1 := congrArg List.length htl
          have h3 := ((mem_fwdPaths_iff G).1 hq_s).2.2.2.1
          simp [hαlen, h3] at h1; omega
        rw [hRetm1_eq]
        exact Finset.mem_sdiff.2 ⟨Finset.mem_union_right _ hmemF, hnotD⟩
    have hv_end_in_Dm : v_end ∈ Dm := by
      have hαlast : α.getLastD pm = v_end := routeSeg_getLastD hulen htm_le pm
      rw [← hαlast]
      exact (mem_dropSub_iff G hchkm hpm_inc hbm.1 (by omega) hbm.2.2.2.1 hα
        hpend_eq hvend_eq (by omega) hα).2 (List.prefix_refl α)
    have hRetm1_not_vend : vtx x u (batEnd R θ (m + 1)) ∉ retInt G R θ a₀ x u (m + 1) := by
      rw [hsucc_start, hRetm1_eq, Finset.mem_sdiff]
      exact fun h => h.2 hv_end_in_Dm
    have hRetm1_adj : ∀ y ∈ retInt G R θ a₀ x u (m + 1),
        G.Adj (vtx x u (batEnd R θ (m + 1))) y → y = prd a₀ u (batEnd R θ (m + 1)) := by
      intro y hy hadj_y
      rw [hsucc_start] at hadj_y ⊢
      rw [hRetm1_eq, Finset.mem_sdiff, bInt, Finset.mem_union] at hy
      have hαlast : α.getLastD pm = v_end := routeSeg_getLastD hulen htm_le pm
      rcases hy.1 with hyR | hyF
      · exfalso
        have hno := (hchkm.2.2 lm hbm.1 (by omega) α hα).2.2 y (Finset.mem_insert_of_mem hyR)
        exact hno (hαlast.symm ▸ hadj_y)
      · simp only [fwdSet, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hyF
        obtain ⟨jy, hjyT, qy, hqy, hqylast⟩ := hyF
        rcases fwdSet_adj_classify G hbm.2.2.2.1 hchkm.2.1 (by omega) hjyT hα hqy
          (by rw [hαlast, hqylast]; exact hadj_y) with hcase | hcase
        · exfalso
          have hyD : y ∈ Dm := by
            rw [← hqylast, mem_dropSub_iff G hchkm hpm_inc hbm.1 (by omega) hbm.2.2.2.1 hα
              hpend_eq hvend_eq hjyT hqy]
            exact ⟨[qy.getLastD pm], hcase.symm⟩
          exact hy.2 hyD
        · have hqylen := ((mem_fwdPaths_iff G).1 hqy).2.2.2.1
          have hlen_c := congrArg List.length hcase
          simp [hqylen, hαlen] at hlen_c
          have hqyne := Walks.ne_nil_of_head ((mem_fwdPaths_iff G).1 hqy).1
          have hqy_eq : qy = α.take (lm + 1) := by
            have := congrArg List.dropLast hcase
            rw [List.dropLast_concat, List.dropLast_eq_take, hαlen] at this
            exact this.symm
          rw [← hqylast, getLastD_eq_getElem hqyne, ← hpend_def, hpend_eq]
          trans qy[lm]'(by omega)
          · congr 1; omega
          · simp only [hqy_eq, List.getElem_take]
    have hRetm1_len : ∀ γ ∈ ipath G (retInt G R θ a₀ x u (m + 1)) x,
        γ.length ≤ totLen θ + 3 * R := by
      intro γ hγ
      have h1 := (mem_ipath_iff G).1 hγ
      have hγ_bInt : γ ∈ ipath G (bInt G R θ a₀ x u m) x :=
        (mem_ipath_iff G).2 ⟨h1.1, h1.2.1, h1.2.2.1, fun w hw => by
          have hw' := h1.2.2.2 w hw; rw [hRetm1_eq] at hw'; exact (Finset.mem_sdiff.1 hw').1⟩
      exact hBm_len γ hγ_bInt
    intro _
    exact ⟨hRetm1_tree, hRetm1_vtx, hRetm1_not_vend, hRetm1_adj, hRetm1_len⟩

/-- Tree structure, rerooting, prefix membership, and length bound for a live batch `bInt k`. -/
private lemma liveAt_bInt_tree {d : ℕ} {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {O : Finset V} {W : V → ℝ} {a₀ x : V} (hadj0 : G.Adj a₀ x)
    {k : ℕ} (hk : k < nBat R θ) {u : List V} (hu : u ∈ rtPre G a₀ x (batAt R θ k).start)
    (hlive : liveAt G d c0 W O R θ a₀ x u k) :
    IsTree G (bInt G R θ a₀ x u k) x ∧
    IsTree G (bInt G R θ a₀ x u k) (vtx x u (batAt R θ k).start) ∧
    u ∈ ipath G (bInt G R θ a₀ x u k) x ∧
    (∀ γ ∈ ipath G (bInt G R θ a₀ x u k) x, γ.length ≤ totLen θ + 3 * R) := by
  have hok : okBef G d c0 W O R θ a₀ x u k := fun k' hk' => hlive k' (by omega)
  have hret := okBef_retInv_ind G hc0 hR hθ hadj0 (le_of_lt hk) (by rw [batEnd_lt R θ hk]) hu hok
    k le_rfl
  obtain ⟨hTx, hlen_bd⟩ := isTree_bInt_of_retInv G hc0 hR hθ hadj0 hk le_rfl hu hret (hlive k le_rfl)
  have hbk := batAt_bounds hc0 hR hθ hk
  have hv_mem : vtx x u (batAt R θ k).start ∈ bInt G R θ a₀ x u k := by
    apply Finset.mem_union_right
    simp only [fwdSet, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    exact ⟨0, by omega, [prd a₀ u (batAt R θ k).start, vtx x u (batAt R θ k).start],
      fwdPaths_zero G (rtPre_adj_prd_vtx G hadj0 hu le_rfl), rfl⟩
  have hu_ipath : u ∈ ipath G (bInt G R θ a₀ x u k) x := by
    obtain ⟨hh, hnd, hch, hulen, _⟩ := rtPre_props G hu
    rw [mem_ipath_iff]
    refine ⟨hh, hnd, hch, fun y hy => ?_⟩
    rw [List.mem_iff_getElem] at hy
    obtain ⟨s, hs, rfl⟩ := hy
    rw [← vtx_eq_getElem (x := x) hs]
    by_cases hlt : s < (batAt R θ k).start
    · have hkpos : 0 < k := by
        cases k with
        | zero =>
          have h0 : (batAt R θ 0).start = 0 := by rw [← batEnd_lt R θ hk, batEnd_zero hc0 hR hθ]
          omega
        | succ k' => exact Nat.succ_pos k'
      exact Finset.mem_union_left _ ((hret hkpos).2.1 s (by rw [batEnd_lt R θ hk]; exact hlt))
    · have hs_eq : s = (batAt R θ k).start := by omega
      subst hs_eq; exact hv_mem
  exact ⟨hTx, isTree_reroot G hTx hv_mem, hu_ipath, hlen_bd⟩

/-- Subtree structure and path-splitting for a descendant `w ∈ extSet u i` (`1 ≤ i ≤ l`). -/
private lemma liveAt_desc_subtree {d : ℕ} {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {O : Finset V} {W : V → ℝ} {a₀ x : V} (hadj0 : G.Adj a₀ x)
    {k : ℕ} (hk : k < nBat R θ) {u : List V} (hu : u ∈ rtPre G a₀ x (batAt R θ k).start)
    (hlive : liveAt G d c0 W O R θ a₀ x u k)
    {i : ℕ} (hi1 : 1 ≤ i) (hil : i ≤ (batAt R θ k).len)
    {w : List V} (hw : w ∈ extSet G a₀ x u i) :
    let a := (batAt R θ k).start
    let p_w := vtx x w (a + i - 1)
    let v_w := vtx x w (a + i)
    let F_w := fwdSet G p_w v_w ((batAt R θ k).dep - i)
    IsTree G F_w v_w ∧
      ∀ γ ∈ ipath G (bInt G R θ a₀ x u k) x, γ.getLastD x ∈ F_w →
        γ.take (a + i + 1) = w ∧ γ.take (a + 1) = u ∧
        γ.drop (a + i) ∈ ipath G F_w v_w ∧
        (γ.drop (a + i)).getLastD v_w = γ.getLastD x ∧
        a + i + 1 ≤ γ.length ∧ (γ.drop (a + i)).length = γ.length - (a + i) := by
  intro a p_w v_w F_w
  have hbk := batAt_bounds hc0 hR hθ hk
  obtain ⟨hw_rt, hwtake⟩ := (mem_extSet_iff G hu).1 hw
  obtain ⟨hwh, hwnd, hwch, hwlen, _⟩ := rtPre_props G hw_rt
  have hulen := (rtPre_props G hu).2.2.2.1
  have htk : w.take (a + 1) = u.take (a + 1) := by rw [hwtake, List.take_of_length_le (by omega)]
  have hpar_eq : p_w = prd a₀ w (a + i) := by
    show vtx x w (a + i - 1) = prd a₀ w (a + i)
    rw [vtx_eq_getElem (by omega), prd_eq_getElem (by omega) (by omega)]
  have hadj_w : G.Adj p_w v_w := hpar_eq ▸ rtPre_adj_prd_vtx G hadj0 hw_rt le_rfl
  set p₀ := prd a₀ u a
  set v₀ := vtx x u a
  have hp0_w : prd a₀ w a = p₀ := prd_eq_of_take_eq htk (by omega) (by omega) le_rfl
  have hv0_w : vtx x w a = v₀ := vtx_eq_of_take_eq htk (by omega) (by omega) le_rfl
  have hchkk := (hlive k le_rfl).2.2
  have hp0_inc : p₀ ∈ insert a₀ (retInt G R θ a₀ x u k) := by
    rw [show p₀ = prd a₀ u (batEnd R θ k) by rw [batEnd_lt R θ hk]]
    exact prd_mem_inc G hc0 hR hθ hadj0 (le_of_lt hk) (by rw [batEnd_lt R θ hk]) hu
  set α := routeSeg a₀ w a i with hα_def
  have hα : α ∈ SCLarge.fwdPaths G p₀ v₀ i := by
    rw [← hp0_w, ← hv0_w]; exact routeSeg_mem_fwdPaths G hadj0 hw_rt le_rfl
  have hαlen : α.length = i + 2 := routeSeg_length hwlen le_rfl
  have hpend_eq : p_w = α[i]'(by omega) := by
    change vtx x w (a + i - 1) = (routeSeg a₀ w a i)[i]'(by rw [← hα_def]; omega)
    rw [routeSeg_getElem (x := x) hwlen le_rfl (by rw [← hα_def]; omega), if_neg (by omega)]
  have hvend_eq : v_w = α[i + 1]'(by omega) := by
    change vtx x w (a + i) = (routeSeg a₀ w a i)[i + 1]'(by rw [← hα_def]; omega)
    rw [routeSeg_getElem (x := x) hwlen le_rfl (by rw [← hα_def]; omega)]
    simp [a]
  have hFw_inj : ∀ j₁ ≤ (batAt R θ k).dep - i, ∀ j₂ ≤ (batAt R θ k).dep - i,
      ∀ r₁ ∈ SCLarge.fwdPaths G p_w v_w j₁, ∀ r₂ ∈ SCLarge.fwdPaths G p_w v_w j₂,
      r₁.getLastD p_w = r₂.getLastD p_w → r₁ = r₂ := by
    intro j₁ hj₁ j₂ hj₂ r₁ hr₁ r₂ hr₂ hlast
    obtain ⟨hm1, hl1⟩ := fwdPaths_subtree_embed G hchkk hp0_inc hα hi1 hpend_eq hvend_eq
      j₁ (by omega) r₁ hr₁
    obtain ⟨hm2, hl2⟩ := fwdPaths_subtree_embed G hchkk hp0_inc hα hi1 hpend_eq hvend_eq
      j₂ (by omega) r₂ hr₂
    have heq := hchkk.2.1 (i + j₁) (by omega) (i + j₂) (by omega) _ hm1 _ hm2 (by rw [hl1, hl2, hlast])
    have hdrop_eq : r₁.drop 2 = r₂.drop 2 := List.append_cancel_left heq
    have hr1 := (mem_fwdPaths_iff G).1 hr₁
    have hr2 := (mem_fwdPaths_iff G).1 hr₂
    rcases r₁ with _ | ⟨a₁, _ | ⟨b₁, t₁⟩⟩
    · simp at hr1
    · simp at hr1
    · rcases r₂ with _ | ⟨a₂, _ | ⟨b₂, t₂⟩⟩
      · simp at hr2
      · simp at hr2
      · simp only [List.head?_cons, Option.some.injEq, List.getElem?_cons_succ,
          List.getElem?_cons_zero] at hr1 hr2
        simp only [List.drop_succ_cons, List.drop_zero] at hdrop_eq
        rw [hr1.1, hr2.1, hr1.2.2.2.2, hr2.2.2.2.2, hdrop_eq]
  have hFw_tree : IsTree G F_w v_w :=
    (isTree_fwdSet G hadj_w (by omega) le_rfl hFw_inj).1
  have hFw_sub : F_w ⊆ fwdSet G p₀ v₀ (batAt R θ k).dep := by
    intro y hy
    simp only [F_w, fwdSet, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hy ⊢
    obtain ⟨j, hj, r, hr, hrlast⟩ := hy
    obtain ⟨hmem, hlast⟩ := fwdPaths_subtree_embed G hchkk hp0_inc hα hi1 hpend_eq hvend_eq
      j (by omega) r hr
    exact ⟨i + j, by omega, α ++ r.drop 2, hmem, hlast.trans hrlast⟩
  have hTx := (liveAt_bInt_tree G hc0 hR hθ hadj0 hk hu hlive).1
  have hok : okBef G d c0 W O R θ a₀ x u k := fun k' hk' => hlive k' (by omega)
  have hret := okBef_retInv_ind G hc0 hR hθ hadj0 (le_of_lt hk) (by rw [batEnd_lt R θ hk]) hu hok
    k le_rfl
  refine ⟨hFw_tree, fun γ hγ hlast_Fw => ?_⟩
  obtain ⟨η, hη, hη_last⟩ := hFw_tree.2.1 (γ.getLastD x) hlast_Fw
  obtain ⟨hηh, hηnd, hηch, hηsub⟩ := (mem_ipath_iff G).1 hη
  have hηne : η ≠ [] := Walks.ne_nil_of_head hηh
  have hw_dl_len : w.dropLast.length = a + i := by simp [hwlen, a]
  have hw_dl_ne : w.dropLast ≠ [] := by intro he; rw [he] at hw_dl_len; simp at hw_dl_len; omega
  have hdisj_dl : ∀ y ∈ w.dropLast, ∀ z ∈ η, y ≠ z := by
    intro y hy z hz heq
    subst heq
    have hyFw : y ∈ F_w := hηsub y hz
    simp only [F_w, fwdSet, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hyFw
    obtain ⟨j, hj, r, hr, hrlast⟩ := hyFw
    obtain ⟨hmem_r, hlast_r⟩ := fwdPaths_subtree_embed G hchkk hp0_inc hα hi1 hpend_eq hvend_eq
      j (by omega) r hr
    rw [List.mem_iff_getElem] at hy
    obtain ⟨s, hs, rfl⟩ := hy
    have hslt : s < a + i := by rw [hw_dl_len] at hs; exact hs
    rw [List.getElem_dropLast] at hrlast
    by_cases hsa : s < a
    · have hkpos : 0 < k := by
        cases k with
        | zero =>
          have h0 : (batAt R θ 0).start = 0 := by rw [← batEnd_lt R θ hk, batEnd_zero hc0 hR hθ]
          omega
        | succ k' => exact Nat.succ_pos k'
      have hu_s : w[s]'(by omega) ∈ retInt G R θ a₀ x u k := by
        have e : w[s]'(by omega) = vtx x u s := by
          rw [vtx_eq_getElem (by omega)]
          exact getElem_eq_of_take_eq hwtake (by omega) (by omega) (by omega)
        rw [e]; exact (hret hkpos).2.1 s (by rw [batEnd_lt R θ hk]; exact hsa)
      have hnot := (hchkk.2.2 (i + j) (by omega) (by omega) _ hmem_r).2.1
      rw [hlast_r, hrlast] at hnot
      exact hnot (Finset.mem_insert_of_mem hu_s)
    · have hq_s : routeSeg a₀ w a (s - a) ∈ SCLarge.fwdPaths G p₀ v₀ (s - a) := by
        rw [← hp0_w, ← hv0_w]; exact routeSeg_mem_fwdPaths G hadj0 hw_rt (by omega)
      have hq_s_last : (routeSeg a₀ w a (s - a)).getLastD p₀ = w[s]'(by omega) := by
        rw [routeSeg_getLastD (x := x) hwlen (by omega), show a + (s - a) = s by omega,
          vtx_eq_getElem (by omega)]
      have heq_p := hchkk.2.1 (s - a) (by omega) (i + j) (by omega) _ hq_s _ hmem_r
        (by rw [hq_s_last, hlast_r, hrlast])
      have hl1 := ((mem_fwdPaths_iff G).1 hq_s).2.2.2.1
      have hl2 := ((mem_fwdPaths_iff G).1 hmem_r).2.2.2.1
      have := congrArg List.length heq_p; omega
  have hconcat_mem : w.dropLast ++ η ∈ ipath G (bInt G R θ a₀ x u k) x := by
    rw [mem_ipath_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [List.head?_append_of_ne_nil _ hw_dl_ne, List.dropLast_eq_take, List.head?_take,
        if_neg (by omega)]; exact hwh
    · exact List.nodup_append.2 ⟨hwnd.sublist (List.dropLast_sublist w), hηnd, hdisj_dl⟩
    · refine List.isChain_append.2 ⟨?_, hηch, fun b hb c hc => ?_⟩
      · rw [List.dropLast_eq_take]; exact hwch.take _
      · have hb' : b = p_w := by
          have h1 := ((Walks.getLastD_eq_iff (a := x) hw_dl_ne).2 hb).symm
          rw [getLastD_eq_getElem hw_dl_ne] at h1
          rw [h1, List.getElem_dropLast]
          show w[w.dropLast.length - 1] = vtx x w (a + i - 1)
          rw [vtx_eq_getElem (by omega)]; congr 1; omega
        have hc' : c = v_w := by rw [hηh] at hc; exact (Option.some.inj hc).symm
        rw [hb', hc']; exact hadj_w
    · intro z hz
      rcases List.mem_append.1 hz with hz1 | hz2
      · rw [List.mem_iff_getElem] at hz1
        obtain ⟨s, hs, rfl⟩ := hz1
        have hslt : s < a + i := by rw [hw_dl_len] at hs; exact hs
        rw [List.getElem_dropLast]
        by_cases hsa : s < a
        · have hkpos : 0 < k := by
            cases k with
            | zero =>
              have h0 : (batAt R θ 0).start = 0 := by rw [← batEnd_lt R θ hk, batEnd_zero hc0 hR hθ]
              omega
            | succ k' => exact Nat.succ_pos k'
          have e : w[s]'(by omega) = vtx x u s := by
            rw [vtx_eq_getElem (by omega)]
            exact getElem_eq_of_take_eq hwtake (by omega) (by omega) (by omega)
          exact Finset.mem_union_left _ (e ▸ (hret hkpos).2.1 s (by rw [batEnd_lt R θ hk]; exact hsa))
        · apply Finset.mem_union_right
          simp only [fwdSet, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
          refine ⟨s - a, by omega, routeSeg a₀ w a (s - a),
            by change routeSeg a₀ w a (s - a) ∈ SCLarge.fwdPaths G p₀ v₀ (s - a)
               rw [← hp0_w, ← hv0_w]; exact routeSeg_mem_fwdPaths G hadj0 hw_rt (by omega), ?_⟩
          rw [routeSeg_getLastD (x := x) hwlen (by omega), show a + (s - a) = s by omega,
            vtx_eq_getElem (by omega)]
      · exact Finset.mem_union_right _ (hFw_sub (hηsub z hz2))
  have hconcat_last : (w.dropLast ++ η).getLastD x = γ.getLastD x := by
    rw [Walks.getLastD_eq_iff (by simp [hw_dl_ne]), List.getLast?_append_of_ne_nil _ hηne,
      ← Walks.getLastD_eq_iff hηne, hη_last]
  have hγ_eq : γ = w.dropLast ++ η := hTx.2.2 γ hγ _ hconcat_mem hconcat_last.symm
  have hη_cons : ∃ ηt, η = v_w :: ηt := by
    cases η with
    | nil => exact absurd rfl hηne
    | cons b t => simp only [List.head?_cons, Option.some.injEq] at hηh; exact ⟨t, by rw [hηh]⟩
  obtain ⟨ηt, hηt⟩ := hη_cons
  have hw_eq_dl : w.dropLast ++ [v_w] = w := by
    have hne_w : w ≠ [] := Walks.ne_nil_of_head hwh
    have hgl : w.getLast hne_w = v_w := by
      rw [List.getLast_eq_getElem]; show w[w.length - 1] = vtx x w (a + i)
      rw [vtx_eq_getElem (by omega)]; congr 1; omega
    rw [← hgl, List.dropLast_append_getLast hne_w]
  have hγ_take_w : γ.take (a + i + 1) = w := by
    rw [hγ_eq, hηt, show w.dropLast ++ v_w :: ηt = (w.dropLast ++ [v_w]) ++ ηt by simp,
      hw_eq_dl, List.take_left' hwlen]
  have hγ_take_u : γ.take (a + 1) = u := by
    have : γ.take (a + 1) = (γ.take (a + i + 1)).take (a + 1) := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    rw [this, hγ_take_w, hwtake]
  have hγ_drop : γ.drop (a + i) = η := by
    rw [hγ_eq, List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega),
      List.nil_append]
  refine ⟨hγ_take_w, hγ_take_u, hγ_drop ▸ hη, by rw [hγ_drop, hη_last], ?_, ?_⟩
  · rw [hγ_eq, List.length_append, hw_dl_len, hηt, List.length_cons]; omega
  · rw [hγ_drop, hγ_eq, List.length_append, hw_dl_len]; omega

/-- Last-ball tree structure, length bound, and path splitting. -/
private lemma last_ball_tree {d : ℕ} {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {O : Finset V} {W : V → ℝ} {a₀ x : V} (hadj0 : G.Adj a₀ x)
    {u : List V} (hu : u ∈ rtPre G a₀ x (totLen θ))
    (hok : okBef G d c0 W O R θ a₀ x u (nBat R θ))
    (hfin : chkFin G d c0 W O R θ a₀ x u) :
    IsTree G (finInt G R θ a₀ x u) (vtx x u (totLen θ)) ∧
    IsTree G (u.toFinset ∪ finInt G R θ a₀ x u) x ∧
    (∀ γ ∈ ipath G (u.toFinset ∪ finInt G R θ a₀ x u) x, γ.length ≤ totLen θ + 3 * R) ∧
    (∀ γ ∈ ipath G (u.toFinset ∪ finInt G R θ a₀ x u) x, γ.getLastD x ∈ finInt G R θ a₀ x u →
      γ.take (totLen θ + 1) = u ∧
      γ.drop (totLen θ) ∈ ipath G (finInt G R θ a₀ x u) (vtx x u (totLen θ)) ∧
      (γ.drop (totLen θ)).getLastD (vtx x u (totLen θ)) = γ.getLastD x ∧
      totLen θ + 1 ≤ γ.length ∧ (γ.drop (totLen θ)).length = γ.length - totLen θ) := by
  set p := prd a₀ u (totLen θ) with hp_def
  set v := vtx x u (totLen θ) with hv_def
  set F := finInt G R θ a₀ x u with hF_def
  have hadj : G.Adj p v := rtPre_adj_prd_vtx G hadj0 hu le_rfl
  have hF_full := isTree_fwdSet G hadj hR (by omega : R ≤ 3 * R) hfin.2.2.2.1
  have hF_tree : IsTree G F v := hF_full.1
  obtain ⟨hh, hnd, hch, hlen, _⟩ := rtPre_props G hu
  have hne : u ≠ [] := Walks.ne_nil_of_head hh
  by_cases hN0 : nBat R θ = 0
  · have htot0 : totLen θ = 0 := by
      have hc := batches_contig hc0 hR hθ
      rw [List.eq_nil_of_length_eq_zero hN0] at hc; exact hc.symm
    have hu_eq : u = [x] := by
      cases u with
      | nil => simp at hh
      | cons a rest =>
        cases rest with
        | nil => simp at hh; rw [hh]
        | cons _ _ => simp [htot0] at hlen
    have hvx : v = x := by rw [hv_def, htot0, vtx_zero_eq hh]
    have hUeq : u.toFinset ∪ F = F := by
      ext y; simp only [hu_eq, List.toFinset_cons, List.toFinset_nil, Finset.mem_union,
        Finset.mem_insert, Finset.notMem_empty, or_false]
      exact ⟨fun h => h.elim (fun hy => hy ▸ hvx ▸ hF_tree.1) id, Or.inr⟩
    refine ⟨hF_tree, by rw [hUeq, ← hvx]; exact hF_tree, fun γ hγ => ?_, fun γ hγ _ => ?_⟩
    · rw [hUeq, ← hvx] at hγ
      obtain ⟨j, hjR, hq⟩ := hF_full.2 γ hγ
      have hql := ((mem_fwdPaths_iff G).1 hq).2.2.2.1
      simp only [List.length_cons] at hql; omega
    · rw [hUeq, ← hvx] at hγ
      have hγh := ((mem_ipath_iff G).1 hγ).1
      have hγne : γ ≠ [] := Walks.ne_nil_of_head hγh
      have htake1 : γ.take 1 = [x] := by
        cases γ with
        | nil => exact absurd rfl hγne
        | cons a rest => simp at hγh; rw [hγh, hvx]; rfl
      refine ⟨by rw [htot0, hu_eq]; exact htake1,
        by rw [htot0, List.drop_zero]; exact hγ,
        by rw [htot0, List.drop_zero, hvx],
        by rw [htot0]; exact List.length_pos_of_ne_nil hγne,
        by rw [htot0, List.drop_zero, Nat.sub_zero]⟩
  · have hNpos : 0 < nBat R θ := Nat.pos_of_ne_zero hN0
    have hRetN := okBef_retInv_ind G hc0 hR hθ hadj0 le_rfl (by rw [batEnd_nBat]) hu hok
      (nBat R θ) le_rfl hNpos
    rw [batEnd_nBat] at hRetN
    have htot_pos : 0 < totLen θ := by
      have hb0 := (batAt_bounds hc0 hR hθ hNpos).1
      have hle := batEnd_mono hc0 hR hθ (by omega : 1 ≤ nBat R θ) le_rfl
      rw [batEnd_succ hc0 hR hθ hNpos, batEnd_nBat] at hle; omega
    set U' := u.dropLast.toFinset with hU'_def
    have hU'_sub : U' ⊆ retInt G R θ a₀ x u (nBat R θ) := by
      intro y hy
      rw [hU'_def, List.mem_toFinset, List.mem_iff_getElem] at hy
      obtain ⟨s, hs, rfl⟩ := hy
      have hslt : s < totLen θ := by simp [hlen] at hs; omega
      rw [List.getElem_dropLast, ← vtx_eq_getElem (by omega : s < u.length)]
      exact hRetN.2.1 s hslt
    have hx_U' : x ∈ U' := by
      rw [hU'_def, List.mem_toFinset, List.mem_iff_getElem]
      refine ⟨0, by simp [hlen]; omega, ?_⟩
      rw [List.getElem_dropLast]
      cases u with
      | nil => exact absurd rfl hne
      | cons a rest => simp at hh; exact hh
    have hU'_tree : IsTree G U' x := by
      refine isTree_prune G hRetN.1 hU'_sub hx_U' ?_
      intro γ hγ hlast w hw
      rw [hU'_def, List.mem_toFinset, List.mem_iff_getElem] at hlast
      obtain ⟨s, hs, hslast⟩ := hlast
      have hslt : s < totLen θ := by simp [hlen] at hs; omega
      have htake_mem : u.take (s + 1) ∈ ipath G (retInt G R θ a₀ x u (nBat R θ)) x := by
        rw [mem_ipath_iff]
        refine ⟨by rw [List.head?_take, if_neg (by omega)]; exact hh, hnd.take, hch.take (s + 1), ?_⟩
        intro z hz
        rw [List.mem_iff_getElem] at hz
        obtain ⟨r, hr, rfl⟩ := hz
        have hrlt : r < s + 1 := by rw [List.length_take] at hr; omega
        rw [List.getElem_take, ← vtx_eq_getElem (by omega : r < u.length)]
        exact hRetN.2.1 r (by omega)
      have htake_last : (u.take (s + 1)).getLastD x = u.dropLast[s]'hs := by
        have hnet : u.take (s + 1) ≠ [] := by
          intro he; have := congrArg List.length he
          rw [List.length_take, hlen, List.length_nil] at this; omega
        rw [getLastD_eq_getElem hnet, List.getElem_dropLast]
        have hlt : (u.take (s + 1)).length = s + 1 := by rw [List.length_take, hlen]; omega
        trans (u.take (s + 1))[s]'(by omega)
        · congr 1; omega
        · rw [List.getElem_take]
      have hγ_eq : γ = u.take (s + 1) := hRetN.1.2.2 γ hγ _ htake_mem (by rw [htake_last, hslast])
      rw [hγ_eq, List.mem_iff_getElem] at hw
      obtain ⟨r, hr, rfl⟩ := hw
      have hrlt : r < s + 1 := by rw [List.length_take] at hr; omega
      rw [List.getElem_take, hU'_def, List.mem_toFinset, List.mem_iff_getElem]
      exact ⟨r, by simp [hlen]; omega, by rw [List.getElem_dropLast]⟩
    have hdisj : Disjoint U' F := by
      rw [Finset.disjoint_left]
      intro y hyU hyF
      have hyR := hU'_sub hyU
      simp only [hF_def, finInt, fwdSet, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hyF
      obtain ⟨j, hj, q, hq, hqlast⟩ := hyF
      cases j with
      | zero =>
        obtain ⟨hhq, _, _, hlenq, h1q⟩ := (mem_fwdPaths_iff G).1 hq
        have hy_eq : y = v := by
          rcases q with _ | ⟨a, _ | ⟨b, rest⟩⟩
          · simp at hlenq
          · simp at hlenq
          · simp at hhq h1q hlenq; subst hhq; subst h1q; simpa [hlenq] using hqlast.symm
        exact hRetN.2.2.1 (by rw [← hv_def, ← hy_eq]; exact hyR)
      | succ j' =>
        have hnot := (hfin.2.2.2.2 (j' + 1) (by omega) (by omega) q hq).2.1
        rw [hqlast] at hnot
        exact hnot (Finset.mem_insert_of_mem hyR)
    have hp_U' : p ∈ U' := by
      rw [hp_def, prd_eq_getElem htot_pos (by omega), hU'_def, List.mem_toFinset, List.mem_iff_getElem]
      exact ⟨totLen θ - 1, by simp [hlen]; omega, by rw [List.getElem_dropLast]⟩
    have hbridge : ∀ y₁ ∈ U', ∀ y₂ ∈ F, G.Adj y₁ y₂ → y₁ = p ∧ y₂ = v := by
      intro y₁ hy₁ y₂ hy₂ hadj12
      have hy₁R := hU'_sub hy₁
      simp only [hF_def, finInt, fwdSet, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hy₂
      obtain ⟨j, hj, q, hq, hqlast⟩ := hy₂
      cases j with
      | zero =>
        obtain ⟨hhq, _, _, hlenq, h1q⟩ := (mem_fwdPaths_iff G).1 hq
        have hy2eq : y₂ = v := by
          rcases q with _ | ⟨a, _ | ⟨b, rest⟩⟩
          · simp at hlenq
          · simp at hlenq
          · simp at hhq h1q hlenq; subst hhq; subst h1q; simpa [hlenq] using hqlast.symm
        exact ⟨hRetN.2.2.2.1 y₁ hy₁R (by rw [← hv_def, ← hy2eq]; exact hadj12.symm), hy2eq⟩
      | succ j' =>
        exfalso
        have hno := (hfin.2.2.2.2 (j' + 1) (by omega) (by omega) q hq).2.2 y₁
          (Finset.mem_insert_of_mem hy₁R)
        exact hno (hqlast.symm ▸ hadj12.symm)
    have hu_split : u = u.dropLast ++ [v] := by
      have := (List.dropLast_append_getLast hne).symm
      have hgl : u.getLast hne = v := by
        rw [List.getLast_eq_getElem, hv_def, vtx_eq_getElem (by omega)]; congr 1; omega
      rwa [hgl] at this
    have hUeq : u.toFinset ∪ F = U' ∪ F := by
      ext y; simp only [Finset.mem_union, List.mem_toFinset, hU'_def]
      constructor
      · rintro (hyu | hyF)
        · rw [hu_split, List.mem_append, List.mem_singleton] at hyu
          rcases hyu with h1 | rfl
          · exact Or.inl h1
          · exact Or.inr hF_tree.1
        · exact Or.inr hyF
      · rintro (hyU' | hyF)
        · exact Or.inl (by rw [hu_split]; exact List.mem_append_left _ hyU')
        · exact Or.inr hyF
    have hglue := isTree_glue G hU'_tree hF_tree hdisj hp_U' hadj hbridge
    have hudl_mem : u.dropLast ∈ ipath G U' x := by
      rw [mem_ipath_iff]
      refine ⟨by rw [List.dropLast_eq_take, List.head?_take, if_neg (by omega)]; exact hh,
        hnd.sublist (List.dropLast_sublist u),
        by rw [List.dropLast_eq_take]; exact hch.take _,
        fun y hy => by rw [hU'_def, List.mem_toFinset]; exact hy⟩
    have hudl_ne : u.dropLast ≠ [] := by
      intro he; have := congrArg List.length he; simp [hlen] at this; omega
    have hudl_last : u.dropLast.getLastD x = p := by
      rw [getLastD_eq_getElem hudl_ne, List.getElem_dropLast, hp_def,
        prd_eq_getElem htot_pos (by omega)]
      congr 1; simp [hlen]
    refine ⟨hF_tree, by rw [hUeq]; exact hglue.1, fun γ hγ => ?_, fun γ hγ hlast_F => ?_⟩
    · rw [hUeq] at hγ
      rcases hglue.2 γ hγ with h1 | ⟨γ₁, γ₂, rfl, h1, hl1, h2⟩
      · have h1_ret : γ ∈ ipath G (retInt G R θ a₀ x u (nBat R θ)) x := by
          have h := (mem_ipath_iff G).1 h1
          exact (mem_ipath_iff G).2 ⟨h.1, h.2.1, h.2.2.1, fun w hw => hU'_sub (h.2.2.2 w hw)⟩
        exact hRetN.2.2.2.2 γ h1_ret
      · have hγ1 : γ₁ = u.dropLast := hU'_tree.2.2 γ₁ h1 u.dropLast hudl_mem (by rw [hl1, hudl_last])
        obtain ⟨j₂, hj2R, hq2⟩ := hF_full.2 γ₂ h2
        have hql := ((mem_fwdPaths_iff G).1 hq2).2.2.2.1
        rw [List.length_append, hγ1, List.length_dropLast, hlen]
        simp only [List.length_cons] at hql; omega
    · rw [hUeq] at hγ
      rcases hglue.2 γ hγ with h1 | ⟨γ₁, γ₂, hγeq, h1, hl1, h2⟩
      · exfalso
        have h1' := (mem_ipath_iff G).1 h1
        have hlast_U' : γ.getLastD x ∈ U' :=
          h1'.2.2.2 _ (List.mem_of_getLast? ((Walks.getLastD_eq_iff (Walks.ne_nil_of_head h1'.1)).1 rfl))
        exact Finset.disjoint_left.1 hdisj hlast_U' hlast_F
      · have hγ1 : γ₁ = u.dropLast := hU'_tree.2.2 γ₁ h1 u.dropLast hudl_mem (by rw [hl1, hudl_last])
        have hγ2_h := ((mem_ipath_iff G).1 h2).1
        have hγ2_ne : γ₂ ≠ [] := Walks.ne_nil_of_head hγ2_h
        obtain ⟨ηt, hηt⟩ : ∃ ηt, γ₂ = v :: ηt := by
          cases γ₂ with
          | nil => exact absurd rfl hγ2_ne
          | cons b t => simp only [List.head?_cons, Option.some.injEq] at hγ2_h; exact ⟨t, by rw [hγ2_h]⟩
        have hdl_len : u.dropLast.length = totLen θ := by simp [hlen]
        have htake_u : γ.take (totLen θ + 1) = u := by
          rw [hγeq, hγ1, hηt, show u.dropLast ++ v :: ηt = (u.dropLast ++ [v]) ++ ηt by simp,
            ← hu_split, List.take_left' hlen]
        have hdrop_γ : γ.drop (totLen θ) = γ₂ := by
          rw [hγeq, hγ1, List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega),
            List.nil_append]
        have hlast_eq : γ₂.getLastD v = γ.getLastD x := by
          have hγne : γ ≠ [] := by rw [hγeq, hγ1]; simp [hudl_ne]
          rw [Walks.getLastD_eq_iff hγ2_ne, ← List.getLast?_append_of_ne_nil u.dropLast hγ2_ne,
            ← hγ1, ← hγeq, ← Walks.getLastD_eq_iff hγne]
        refine ⟨htake_u, hdrop_γ ▸ h2, hdrop_γ ▸ hlast_eq, ?_, ?_⟩
        · rw [hγeq, hγ1, List.length_append, hdl_len, hηt, List.length_cons]; omega
        · rw [hdrop_γ, hγeq, hγ1, List.length_append, hdl_len]; omega

/-! ### Common prefix length and tree path reduction -/

private def commonPrefLen {α : Type*} [DecidableEq α] : List α → List α → ℕ
  | a :: as, b :: bs => if a = b then 1 + commonPrefLen as bs else 0
  | _, _ => 0

private lemma commonPrefLen_le_left {α : Type*} [DecidableEq α] :
    ∀ (u γ : List α), commonPrefLen u γ ≤ u.length
  | [], _ => by simp [commonPrefLen]
  | _ :: _, [] => by simp [commonPrefLen]
  | a :: as, b :: bs => by
    unfold commonPrefLen
    split_ifs
    · have := commonPrefLen_le_left as bs; simp; omega
    · simp

private lemma commonPrefLen_le_right {α : Type*} [DecidableEq α] :
    ∀ (u γ : List α), commonPrefLen u γ ≤ γ.length
  | [], _ => by simp [commonPrefLen]
  | _ :: _, [] => by simp [commonPrefLen]
  | a :: as, b :: bs => by
    unfold commonPrefLen
    split_ifs
    · have := commonPrefLen_le_right as bs; simp; omega
    · simp

private lemma take_commonPrefLen_eq {α : Type*} [DecidableEq α] :
    ∀ (u γ : List α), u.take (commonPrefLen u γ) = γ.take (commonPrefLen u γ)
  | [], _ => by simp [commonPrefLen]
  | _ :: _, [] => by simp [commonPrefLen]
  | a :: as, b :: bs => by
    unfold commonPrefLen
    split_ifs with h
    · subst h; simp only [Nat.add_comm 1, List.take_succ_cons]; congr 1
      exact take_commonPrefLen_eq as bs
    · simp

private lemma commonPrefLen_pos_of_head_eq {α : Type*} [DecidableEq α] {x : α}
    {u γ : List α} (hu : u.head? = some x) (hγ : γ.head? = some x) :
    1 ≤ commonPrefLen u γ := by
  cases u with
  | nil => simp at hu
  | cons a as =>
    cases γ with
    | nil => simp at hγ
    | cons b bs =>
      simp only [List.head?_cons, Option.some.injEq] at hu hγ
      subst hu; subst hγ; simp [commonPrefLen]

private lemma getElem_commonPrefLen_ne {α : Type*} [DecidableEq α] :
    ∀ (u γ : List α) (h1 : commonPrefLen u γ < u.length) (h2 : commonPrefLen u γ < γ.length),
      u[commonPrefLen u γ]'h1 ≠ γ[commonPrefLen u γ]'h2
  | [], _, h1, _ => by simp at h1
  | _ :: _, [], _, h2 => by simp at h2
  | a :: as, b :: bs, h1, h2 => by
    by_cases hab : a = b
    · subst hab
      have h1' : commonPrefLen as bs < as.length := by simp [commonPrefLen] at h1; omega
      have h2' : commonPrefLen as bs < bs.length := by simp [commonPrefLen] at h2; omega
      have hrec := getElem_commonPrefLen_ne as bs h1' h2'
      simpa [commonPrefLen, Nat.add_comm 1] using hrec
    · simp [commonPrefLen, hab]

/-- In a tree `I` rooted at `x`, reducing the unreduced walk `u.reverse ++ γ` at the longest
common prefix `t = commonPrefLen u γ - 1` produces a simple path in `ipath G I (u.getLastD x)`
of length `L + 2j - a + 1` where `j = a - t`. -/
private lemma tree_reduce_path {I : Finset V} {x : V} (hT : IsTree G I x)
    {u γ : List V} {a L : ℕ}
    (hu : u ∈ ipath G I x) (hulen : u.length = a + 1)
    (hγ : γ ∈ ipath G I x) (hγlen : γ.length = L + 1) :
    let t := commonPrefLen u γ - 1
    let j := a - t
    let r := u.getLastD x
    let η := (u.drop t).reverse ++ γ.drop (t + 1)
    j ≤ a ∧ a - j ≤ L ∧ u.take (a - j + 1) = γ.take (a - j + 1) ∧
    η ∈ ipath G I r ∧ η.getLastD r = γ.getLastD x ∧ η.length = (L + 2 * j - a) + 1 := by
  intro t j r η
  obtain ⟨huh, hund, huch, husub⟩ := (mem_ipath_iff G).1 hu
  obtain ⟨hγh, hγnd, hγch, hγsub⟩ := (mem_ipath_iff G).1 hγ
  have hpos : 1 ≤ commonPrefLen u γ := commonPrefLen_pos_of_head_eq huh hγh
  have hle_u : commonPrefLen u γ ≤ a + 1 := hulen ▸ commonPrefLen_le_left u γ
  have hle_γ : commonPrefLen u γ ≤ L + 1 := hγlen ▸ commonPrefLen_le_right u γ
  have ht_add : t + 1 = commonPrefLen u γ := by omega
  have ht_eq_aj : a - j = t := by omega
  have htake : u.take (a - j + 1) = γ.take (a - j + 1) := by
    rw [ht_eq_aj, ht_add]; exact take_commonPrefLen_eq u γ
  have hut_eq_γt : u[t]'(by omega) = γ[t]'(by omega) :=
    getElem_eq_of_take_eq (take_commonPrefLen_eq u γ) (by omega)
      (by rw [List.length_take]; omega) (by omega) |>.trans (by rw [List.getElem_take])
  have hdisj : ∀ w ∈ (u.drop t).reverse, ∀ z ∈ γ.drop (t + 1), w ≠ z := by
    intro w hw z hz heq
    subst heq
    rw [List.mem_reverse, List.mem_iff_getElem] at hw
    rw [List.mem_iff_getElem] at hz
    obtain ⟨i₁, hi₁, hw1⟩ := hw
    obtain ⟨i₂, hi₂, hw2⟩ := hz
    simp only [List.length_drop, hulen, hγlen] at hi₁ hi₂
    simp only [List.getElem_drop] at hw1 hw2
    have hp1 : u.take (t + i₁ + 1) ∈ ipath G I x :=
      (mem_ipath_iff G).2 ⟨by rw [List.head?_take, if_neg (by omega)]; exact huh,
        hund.take, huch.take _, fun y hy => husub y (List.mem_of_mem_take hy)⟩
    have hp2 : γ.take (t + 1 + i₂ + 1) ∈ ipath G I x :=
      (mem_ipath_iff G).2 ⟨by rw [List.head?_take, if_neg (by omega)]; exact hγh,
        hγnd.take, hγch.take _, fun y hy => hγsub y (List.mem_of_mem_take hy)⟩
    have hl1 : (u.take (t + i₁ + 1)).getLastD x = w := by
      have hne1 : u.take (t + i₁ + 1) ≠ [] := by
        intro he; have := congrArg List.length he; rw [List.length_take, hulen] at this; simp at this
      rw [getLastD_eq_getElem hne1]
      have hlt : (u.take (t + i₁ + 1)).length = t + i₁ + 1 := by rw [List.length_take, hulen]; omega
      trans (u.take (t + i₁ + 1))[t + i₁]'(by omega)
      · congr 1; omega
      · rw [List.getElem_take]; exact hw1
    have hl2 : (γ.take (t + 1 + i₂ + 1)).getLastD x = w := by
      have hne2 : γ.take (t + 1 + i₂ + 1) ≠ [] := by
        intro he; have := congrArg List.length he; rw [List.length_take, hγlen] at this; simp at this
      rw [getLastD_eq_getElem hne2]
      have hlt : (γ.take (t + 1 + i₂ + 1)).length = t + 1 + i₂ + 1 := by
        rw [List.length_take, hγlen]; omega
      trans (γ.take (t + 1 + i₂ + 1))[t + 1 + i₂]'(by omega)
      · congr 1; omega
      · rw [List.getElem_take]; exact hw2
    have hpeq := hT.2.2 _ hp1 _ hp2 (hl1.trans hl2.symm)
    have hlen_p := congrArg List.length hpeq
    rw [List.length_take, List.length_take, hulen, hγlen] at hlen_p
    have hlt_u : commonPrefLen u γ < u.length := by omega
    have hlt_γ : commonPrefLen u γ < γ.length := by omega
    have heq_next : u[commonPrefLen u γ]'hlt_u = γ[commonPrefLen u γ]'hlt_γ := by
      have hc := congrArg (fun l => l[commonPrefLen u γ]?) hpeq
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega),
        List.getElem?_eq_getElem hlt_u, List.getElem?_eq_getElem hlt_γ] at hc
      exact Option.some.inj hc
    exact getElem_commonPrefLen_ne u γ hlt_u hlt_γ heq_next
  have hud_ne : u.drop t ≠ [] := by
    intro he; have := congrArg List.length he; simp [hulen] at this; omega
  have hrev_ne : (u.drop t).reverse ≠ [] := by simp [hud_ne]
  have hune : u ≠ [] := Walks.ne_nil_of_head huh
  have hγne : γ ≠ [] := Walks.ne_nil_of_head hγh
  have hrev_head : (u.drop t).reverse.head? = some r := by
    rw [List.head?_reverse]
    have hgl : (u.drop t).getLast? = u.getLast? := by
      have := congrArg List.getLast? (List.take_append_drop t u)
      rwa [List.getLast?_append_of_ne_nil _ hud_ne] at this
    rw [hgl, (Walks.getLastD_eq_iff hune).1 rfl]
  have hrev_last : (u.drop t).reverse.getLast? = some (u[t]'(by omega)) := by
    rw [List.getLast?_reverse, List.head?_drop, List.getElem?_eq_getElem (by omega)]
  have hη_mem : η ∈ ipath G I r := by
    rw [mem_ipath_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [List.head?_append_of_ne_nil _ hrev_ne]; exact hrev_head
    · exact List.nodup_append.2 ⟨List.nodup_reverse.2 (hund.sublist (List.drop_sublist _ _)),
        hγnd.sublist (List.drop_sublist _ _), hdisj⟩
    · refine List.isChain_append.2 ⟨
        List.isChain_reverse.2 ((isChain_drop_aux t huch).imp fun _ _ h => h.symm),
        isChain_drop_aux (t + 1) hγch, fun b hb c hc => ?_⟩
      rw [hrev_last] at hb
      have hb' : b = u[t]'(by omega) := (Option.some.inj hb).symm
      rw [List.head?_drop] at hc
      have ht1_lt : t + 1 < γ.length := by
        by_contra hge
        rw [List.getElem?_eq_none (by omega)] at hc; simp at hc
      rw [List.getElem?_eq_getElem ht1_lt] at hc
      have hc' : c = γ[t + 1]'ht1_lt := (Option.some.inj hc).symm
      rw [hb', hut_eq_γt, hc']
      exact List.isChain_iff_getElem.1 hγch t ht1_lt
    · intro y hy
      rcases List.mem_append.1 hy with hy1 | hy2
      · exact husub y (List.mem_of_mem_drop (List.mem_reverse.1 hy1))
      · exact hγsub y (List.mem_of_mem_drop hy2)
  have hη_last : η.getLastD r = γ.getLastD x := by
    by_cases hdrop_nil : γ.drop (t + 1) = []
    · have htL : t = L := by
        have := congrArg List.length hdrop_nil; simp [hγlen] at this; omega
      have hη_eq : η = (u.drop t).reverse := by simp [η, hdrop_nil]
      rw [hη_eq, Walks.getLastD_eq_iff hrev_ne, hrev_last, hut_eq_γt, getLastD_eq_getElem hγne]
      congr 2; omega
    · rw [Walks.getLastD_eq_iff (by simp [η, hrev_ne]), List.getLast?_append_of_ne_nil _ hdrop_nil]
      have hgl : (γ.drop (t + 1)).getLast? = γ.getLast? := by
        have := congrArg List.getLast? (List.take_append_drop (t + 1) γ)
        rwa [List.getLast?_append_of_ne_nil _ hdrop_nil] at this
      rw [hgl, (Walks.getLastD_eq_iff hγne).1 rfl]
  have hη_len : η.length = (L + 2 * j - a) + 1 := by
    simp only [η, List.length_append, List.length_reverse, List.length_drop, hulen, hγlen]
    omega
  exact ⟨by omega, by omega, htake, hη_mem, hη_last, hη_len⟩

end tree_geom

/-! ## Section 6: Level-`L` `ℓ^b` bounds, length bound, and `coef_form_proof` -/

section level_bounds

open Classical

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma liftG_add (I : Finset V) (x : V) (f₁ f₂ : V → ℝ) (γ : List V) :
    liftG G I x (fun ζ => f₁ ζ + f₂ ζ) γ = liftG G I x f₁ γ + liftG G I x f₂ γ := by
  unfold liftG; split_ifs <;> ring

private lemma liftG_sum {ι : Type*} (I : Finset V) (x : V) (s : Finset ι) (f : ι → V → ℝ)
    (γ : List V) :
    liftG G I x (fun ζ => ∑ i ∈ s, f i ζ) γ = ∑ i ∈ s, liftG G I x (f i) γ := by
  unfold liftG; split_ifs
  · rfl
  · simp

private lemma hbField_sum_le_of_inj {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {b CH lamLo : ℝ} (hlo : 0 < lamLo) (hb0 : 0 < b)
    (hB : HbBridgePosStmt d) (sl : Walks.SlotLabel G d) (P : HBProv d) (hP : HBValid d lamLo b CH P)
    {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v)
    {I : Finset V} {r x : V} (hT : TreeReg G d lamLo lam I r)
    {a0 : ℝ} {wv : V → ℝ} (hwv_adj : ∀ y, wv y ≠ 0 → G.Adj r y)
    (hwv_le : |a0| + ∑ y, |wv y| ≤ 1)
    {σ : V → Bool} (hσ : 0 < SCProb.hcMu G lam σ) (m : ℕ)
    (S : Finset (List V)) (φ : List V → List V)
    (hmaps : ∀ γ ∈ S, φ γ ∈ (ipath G I r).filter (fun η => η.length = m + 1))
    (hinj : Set.InjOn φ (S : Set (List V)))
    (hlast : ∀ γ ∈ S, (φ γ).getLastD r = γ.getLastD x) :
    ∑ γ ∈ S, |hbField G d sl P lam I r a0 wv σ (γ.getLastD x)| ^ b ≤
      CH * (d : ℝ) ^ (-((b - 1) * (m : ℝ))) := by
  have hb_raw := (hB lamLo b CH hlo V G hdeg sl P hP lam hlam I r hT a0 wv hwv_adj hwv_le).2.2 hb0 σ hσ m
  have hrew : ∑ η ∈ (ipath G I r).filter (fun η => η.length = m + 1),
        ((d : ℝ)⁻¹) ^ m * |(d : ℝ) ^ m * hbField G d sl P lam I r a0 wv σ (η.getLastD r)| ^ b =
      (d : ℝ) ^ ((b - 1) * (m : ℝ)) *
        ∑ η ∈ (ipath G I r).filter (fun η => η.length = m + 1),
          |hbField G d sl P lam I r a0 wv σ (η.getLastD r)| ^ b := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun η _ => level_term_eq hd b m _
  rw [hrew] at hb_raw
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hpow_pos : 0 < (d : ℝ) ^ ((b - 1) * (m : ℝ)) := Real.rpow_pos_of_pos hdpos _
  have hfull : ∑ η ∈ (ipath G I r).filter (fun η => η.length = m + 1),
        |hbField G d sl P lam I r a0 wv σ (η.getLastD r)| ^ b ≤
      CH * (d : ℝ) ^ (-((b - 1) * (m : ℝ))) := by
    rw [Real.rpow_neg hdpos.le, ← div_eq_mul_inv, le_div_iff₀' hpow_pos]
    exact hb_raw
  calc ∑ γ ∈ S, |hbField G d sl P lam I r a0 wv σ (γ.getLastD x)| ^ b
      = ∑ γ ∈ S, |hbField G d sl P lam I r a0 wv σ ((φ γ).getLastD r)| ^ b :=
        Finset.sum_congr rfl fun γ hγ => by rw [hlast γ hγ]
    _ = ∑ η ∈ S.image φ, |hbField G d sl P lam I r a0 wv σ (η.getLastD r)| ^ b :=
        (Finset.sum_image (f := fun η : List V => |hbField G d sl P lam I r a0 wv σ (η.getLastD r)| ^ b)
          (fun a ha b' hb' h => hinj ha hb' h)).symm
    _ ≤ ∑ η ∈ (ipath G I r).filter (fun η => η.length = m + 1),
          |hbField G d sl P lam I r a0 wv σ (η.getLastD r)| ^ b :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.2 hmaps)
          fun _ _ _ => Real.rpow_nonneg (abs_nonneg _) b
    _ ≤ CH * (d : ℝ) ^ (-((b - 1) * (m : ℝ))) := hfull

private lemma pow_d_cancel_tree {d : ℕ} (hd : 2 ≤ d) (b : ℝ) {a j L : ℕ}
    (hj : j ≤ a) (hL : a - j ≤ L) :
    (d : ℝ) ^ ((b - 1) * (L : ℝ)) * ((d : ℝ) ^ j) ^ (b - 1) *
        (((d : ℝ)⁻¹) ^ a) ^ b * (d : ℝ) ^ (-((b - 1) * ((L + 2 * j - a : ℕ) : ℝ))) =
      ((d : ℝ) ^ (-(b - 1))) ^ j * ((d : ℝ)⁻¹) ^ a := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hsub : ((L + 2 * j - a : ℕ) : ℝ) = (L : ℝ) + 2 * (j : ℝ) - (a : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hsub, ← Real.rpow_natCast (d : ℝ) j, ← Real.rpow_mul hdpos.le,
    inv_pow, ← Real.rpow_natCast (d : ℝ) a, ← Real.rpow_neg hdpos.le,
    ← Real.rpow_mul hdpos.le, ← Real.rpow_natCast ((d : ℝ) ^ (-(b - 1))) j,
    ← Real.rpow_mul hdpos.le]
  rw [← Real.rpow_add hdpos, ← Real.rpow_add hdpos, ← Real.rpow_add hdpos, ← Real.rpow_add hdpos]
  congr 1; ring

private lemma pow_d_cancel_desc {d : ℕ} (hd : 2 ≤ d) (b : ℝ) {a i l L : ℕ}
    (hil : i ≤ l) (hL : a + i ≤ L) :
    (d : ℝ) ^ ((b - 1) * (L : ℝ)) * (((d : ℝ)⁻¹) ^ a) ^ b *
        (d : ℝ) ^ (-((b - 1) * ((L - (a + i) : ℕ) : ℝ))) *
        (d : ℝ) ^ ((b - 1) * ((l - i : ℕ) : ℝ)) * (((d : ℝ)⁻¹) ^ l) ^ b =
      ((d : ℝ)⁻¹) ^ (a + l) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hsub1 : ((L - (a + i) : ℕ) : ℝ) = (L : ℝ) - (a : ℝ) - (i : ℝ) := by
    rw [Nat.cast_sub hL]; push_cast; ring
  have hsub2 : ((l - i : ℕ) : ℝ) = (l : ℝ) - (i : ℝ) := by
    rw [Nat.cast_sub hil]
  rw [hsub1, hsub2, inv_pow, inv_pow, inv_pow,
    ← Real.rpow_natCast (d : ℝ) a, ← Real.rpow_neg hdpos.le, ← Real.rpow_mul hdpos.le,
    ← Real.rpow_natCast (d : ℝ) l, ← Real.rpow_neg hdpos.le, ← Real.rpow_mul hdpos.le,
    ← Real.rpow_natCast (d : ℝ) (a + l), ← Real.rpow_neg hdpos.le]
  rw [← Real.rpow_add hdpos, ← Real.rpow_add hdpos, ← Real.rpow_add hdpos, ← Real.rpow_add hdpos]
  congr 1; push_cast; ring

private lemma pow_d_cancel_fin {d : ℕ} (hd : 2 ≤ d) (b : ℝ) {T L : ℕ} (hL : T ≤ L) :
    (d : ℝ) ^ ((b - 1) * (L : ℝ)) * (((d : ℝ)⁻¹) ^ T) ^ b *
        (d : ℝ) ^ (-((b - 1) * ((L - T : ℕ) : ℝ))) =
      ((d : ℝ)⁻¹) ^ T := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hsub : ((L - T : ℕ) : ℝ) = (L : ℝ) - (T : ℝ) := Nat.cast_sub hL
  rw [hsub, inv_pow, ← Real.rpow_natCast (d : ℝ) T, ← Real.rpow_neg hdpos.le,
    ← Real.rpow_mul hdpos.le, ← Real.rpow_add hdpos, ← Real.rpow_add hdpos]
  congr 1; ring

/-- Unified level-`L` `L^b` bound for a batch-tree field (`BatTerm1` and `BatTerm3`). -/
private lemma tree_bat_term_Lp_bound {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {b CH lamLo Cb c0 : ℝ} {K R : ℕ} (hb : 2 < b) (hCH : 0 ≤ CH) (hlo : 0 < lamLo)
    (hc0 : 0 < c0) (hR : 1 ≤ R)
    (hB : HbBridgePosStmt d) (sl : Walks.SlotLabel G d) (P : HBProv d) (hP : HBValid d lamLo b CH P)
    {lam : V → ℝ} {O : Finset V} {W : V → ℝ} {a₀ x : V}
    (hrow : RowOK G d lamLo Cb lam O W a₀ x)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {k : ℕ} (hk : k < nBat R θ) {σ : V → Bool} (hσ : 0 < SCProb.hcMu G lam σ)
    (M : List V → ℝ) (a0 : ℝ) (wv : List V → V → ℝ) (CM : ℝ) (hCM : 0 ≤ CM)
    (hwv_ok : ∀ u ∈ rtPre G a₀ x (batAt R θ k).start, liveAt G d c0 W O R θ a₀ x u k →
      (∀ y, wv u y ≠ 0 → G.Adj (vtx x u (batAt R θ k).start) y) ∧ |a0| + ∑ y, |wv u y| ≤ 1)
    (hM_bd : ∑ u ∈ rtPre G a₀ x (batAt R θ k).start,
        ((d : ℝ)⁻¹) ^ (batAt R θ k).start *
          (if liveAt G d c0 W O R θ a₀ x u k then |M u| ^ b else 0) ≤ CM)
    (L : ℕ) :
    (d : ℝ) ^ ((1 - 1 / b) * (L : ℝ)) *
      (∑ γ ∈ (Walks.pfrom G x).filter (fun γ => γ.length = L + 1),
        |∑ u ∈ rtPre G a₀ x (batAt R θ k).start,
          ((d : ℝ)⁻¹) ^ (batAt R θ k).start *
          (if liveAt G d c0 W O R θ a₀ x u k then
            liftG G (bInt G R θ a₀ x u k) x (fun ζ => M u *
              hbField G d sl P lam (bInt G R θ a₀ x u k) (vtx x u (batAt R θ k).start)
                a0 (wv u) σ ζ) γ
          else 0)| ^ b) ^ (1 / b) ≤
      (1 - (d : ℝ) ^ (-(1 - 1 / b)))⁻¹ * (CH * CM) ^ (1 / b) := by
  set a := (batAt R θ k).start
  set PL := (Walks.pfrom G x).filter (fun γ => γ.length = L + 1)
  have hb0 : 0 < b := by linarith
  have hb1 : 1 ≤ b := by linarith
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hlam_nn : ∀ v, 0 ≤ lam v := fun v => by
    rcases hrow.lam_ok v with h | h
    · rw [h]
    · exact hlo.le.trans h.1
  let F : List V → List V → ℝ := fun u γ =>
    ((d : ℝ)⁻¹) ^ a *
      (if liveAt G d c0 W O R θ a₀ x u k then
        liftG G (bInt G R θ a₀ x u k) x (fun ζ => M u *
          hbField G d sl P lam (bInt G R θ a₀ x u k) (vtx x u a) a0 (wv u) σ ζ) γ
      else 0)
  let Sj : ℕ → List V → ℝ := fun j γ =>
    ∑ u ∈ (rtPre G a₀ x a).filter (fun u => a - (commonPrefLen u γ - 1) = j), F u γ
  have hsplit_F : ∀ γ ∈ PL, ∑ u ∈ rtPre G a₀ x a, F u γ = ∑ j ∈ range (a + 1), Sj j γ := by
    intro γ _
    rw [← Finset.sum_fiberwise_of_maps_to (s := rtPre G a₀ x a) (t := range (a + 1))
      (g := fun u => a - (commonPrefLen u γ - 1))
      (fun _ _ => Finset.mem_range.2 (by omega))]
  have hmink : (∑ γ ∈ PL, |∑ u ∈ rtPre G a₀ x a, F u γ| ^ b) ^ (1 / b) ≤
      ∑ j ∈ range (a + 1), (∑ γ ∈ PL, |Sj j γ| ^ b) ^ (1 / b) := by
    have heq : ∑ γ ∈ PL, |∑ u ∈ rtPre G a₀ x a, F u γ| ^ b =
        ∑ γ ∈ PL, |∑ j ∈ range (a + 1), Sj j γ| ^ b :=
      Finset.sum_congr rfl fun γ hγ => by rw [hsplit_F γ hγ]
    rw [heq]; exact Lp_sum_le PL (range (a + 1)) Sj hb1
  have hj_bound : ∀ j ∈ range (a + 1),
      (d : ℝ) ^ ((1 - 1 / b) * (L : ℝ)) * (∑ γ ∈ PL, |Sj j γ| ^ b) ^ (1 / b) ≤
        ((d : ℝ) ^ (-(1 - 1 / b))) ^ j * (CH * CM) ^ (1 / b) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hjle : j ≤ a := by omega
    by_cases hL : a - j ≤ L
    · have hS_b : (d : ℝ) ^ ((b - 1) * (L : ℝ)) * ∑ γ ∈ PL, |Sj j γ| ^ b ≤
          ((d : ℝ) ^ (-(b - 1))) ^ j * (CH * CM) := by
        have hpt : ∀ γ ∈ PL, |Sj j γ| ^ b ≤ ((d : ℝ) ^ j) ^ (b - 1) *
            ∑ u ∈ (rtPre G a₀ x a).filter (fun u => a - (commonPrefLen u γ - 1) = j),
              |F u γ| ^ b := by
          intro γ hγ
          have hγh : γ.head? = some x := (Walks.mem_pfrom.1 (Finset.mem_filter.1 hγ).1).1
          have hsub : (rtPre G a₀ x a).filter (fun u => a - (commonPrefLen u γ - 1) = j) ⊆
              (rtPre G a₀ x a).filter (fun u => u.take (a - j + 1) = γ.take (a - j + 1)) := by
            intro u hu
            rw [Finset.mem_filter] at hu ⊢
            refine ⟨hu.1, ?_⟩
            have huh := (rtPre_props G hu.1).1
            have hulen := (rtPre_props G hu.1).2.2.2.1
            have hpos := commonPrefLen_pos_of_head_eq huh hγh
            have hle := commonPrefLen_le_left u γ
            have hce : commonPrefLen u γ = a - j + 1 := by omega
            rw [← hce]; exact take_commonPrefLen_eq u γ
          have hcard : (((rtPre G a₀ x a).filter (fun u => a - (commonPrefLen u γ - 1) = j)).card : ℝ) ≤
              (d : ℝ) ^ j := by
            exact_mod_cast (Finset.card_le_card hsub).trans
              (card_rtPre_take_eq_le G hdeg hrow.dart a j hjle (γ.take (a - j + 1)))
          calc |Sj j γ| ^ b
              ≤ ((((rtPre G a₀ x a).filter (fun u => a - (commonPrefLen u γ - 1) = j)).card : ℝ) ^ (b - 1)) *
                  ∑ u ∈ (rtPre G a₀ x a).filter (fun u => a - (commonPrefLen u γ - 1) = j),
                    |F u γ| ^ b := rpow_abs_sum_le _ _ hb1
            _ ≤ ((d : ℝ) ^ j) ^ (b - 1) *
                  ∑ u ∈ (rtPre G a₀ x a).filter (fun u => a - (commonPrefLen u γ - 1) = j),
                    |F u γ| ^ b :=
                mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow (Nat.cast_nonneg _) hcard (by linarith))
                  (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) b)
        have hswap : ∑ γ ∈ PL, ∑ u ∈ (rtPre G a₀ x a).filter (fun u => a - (commonPrefLen u γ - 1) = j),
              |F u γ| ^ b =
            ∑ u ∈ rtPre G a₀ x a,
              ∑ γ ∈ PL.filter (fun γ => a - (commonPrefLen u γ - 1) = j), |F u γ| ^ b := by
          simp_rw [Finset.sum_filter]
          exact Finset.sum_comm
        have hu_inner : ∀ u ∈ rtPre G a₀ x a,
            ∑ γ ∈ PL.filter (fun γ => a - (commonPrefLen u γ - 1) = j), |F u γ| ^ b ≤
              (((d : ℝ)⁻¹) ^ a) ^ b * (if liveAt G d c0 W O R θ a₀ x u k then |M u| ^ b else 0) *
                (CH * (d : ℝ) ^ (-((b - 1) * ((L + 2 * j - a : ℕ) : ℝ)))) := by
          intro u hu
          by_cases hlive : liveAt G d c0 W O R θ a₀ x u k
          · rw [if_pos hlive]
            obtain ⟨hTx, hTr, hu_ip, _⟩ := liveAt_bInt_tree G hc0 hR hθ hrow.dart hk hu hlive
            have hulen := (rtPre_props G hu).2.2.2.1
            have hur : u.getLastD x = vtx x u a := by
              rw [getLastD_eq_getElem_of_length x hulen, vtx_eq_getElem (by omega)]
            set I := bInt G R θ a₀ x u k
            set r := vtx x u a
            set S_u := PL.filter (fun γ => a - (commonPrefLen u γ - 1) = j ∧ γ ∈ ipath G I x)
            have hF_simp : ∑ γ ∈ PL.filter (fun γ => a - (commonPrefLen u γ - 1) = j), |F u γ| ^ b =
                (((d : ℝ)⁻¹) ^ a) ^ b * |M u| ^ b *
                  ∑ γ ∈ S_u, |hbField G d sl P lam I r a0 (wv u) σ (γ.getLastD x)| ^ b := by
              dsimp only [S_u]
              rw [Finset.mul_sum, Finset.sum_filter (s := PL), Finset.sum_filter (s := PL)]
              refine Finset.sum_congr rfl fun γ hγ => ?_
              have hγp : γ ∈ Walks.pfrom G x := (Finset.mem_filter.1 hγ).1
              by_cases h1 : a - (commonPrefLen u γ - 1) = j
              · by_cases h2 : γ ∈ ipath G I x
                · have hlift : liftG G (bInt G R θ a₀ x u k) x (fun ζ => M u *
                      hbField G d sl P lam (bInt G R θ a₀ x u k) (vtx x u a) a0 (wv u) σ ζ) γ =
                      M u * hbField G d sl P lam I r a0 (wv u) σ (γ.getLastD x) := by
                    unfold liftG; rw [if_pos ⟨hγp, ((mem_ipath_iff G).1 h2).2.2.2⟩]
                  simp only [F, h1, h2, and_self, ↓reduceIte, if_pos hlive, hlift]
                  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((d : ℝ)⁻¹) ^ a),
                    Real.mul_rpow (by positivity) (mul_nonneg (abs_nonneg _) (abs_nonneg _)),
                    Real.mul_rpow (abs_nonneg _) (abs_nonneg _), mul_assoc]
                · have hlift : liftG G (bInt G R θ a₀ x u k) x (fun ζ => M u *
                      hbField G d sl P lam (bInt G R θ a₀ x u k) (vtx x u a) a0 (wv u) σ ζ) γ = 0 := by
                    unfold liftG
                    rw [if_neg (fun h => h2 (Finset.mem_filter.2 ⟨h.1, h.2⟩))]
                  simp only [F, h1, h2, and_false, ↓reduceIte, if_pos hlive, hlift, mul_zero,
                    abs_zero, Real.zero_rpow hb0.ne']
              · simp [h1]
            rw [hF_simp]
            let φ : List V → List V := fun γ =>
              (u.drop (commonPrefLen u γ - 1)).reverse ++ γ.drop (commonPrefLen u γ)
            have hmaps : ∀ γ ∈ S_u, φ γ ∈ (ipath G I r).filter (fun η => η.length = (L + 2 * j - a) + 1) := by
              intro γ hγ
              rw [Finset.mem_filter] at hγ
              obtain ⟨hγPL, hjeq, hγip⟩ := hγ
              have hγlen : γ.length = L + 1 := (Finset.mem_filter.1 hγPL).2
              have hred := tree_reduce_path G hTx hu_ip hulen hγip hγlen
              have hpos := commonPrefLen_pos_of_head_eq (rtPre_props G hu).1
                ((mem_ipath_iff G).1 hγip).1
              have hdrop_eq : commonPrefLen u γ - 1 + 1 = commonPrefLen u γ := by omega
              rw [Finset.mem_filter]
              refine ⟨?_, ?_⟩
              · dsimp only [φ]; rw [← hur, ← hdrop_eq]; exact hred.2.2.2.1
              · dsimp only [φ]; rw [← hjeq, ← hdrop_eq]; exact hred.2.2.2.2.2
            have hlast : ∀ γ ∈ S_u, (φ γ).getLastD r = γ.getLastD x := by
              intro γ hγ
              rw [Finset.mem_filter] at hγ
              obtain ⟨hγPL, _, hγip⟩ := hγ
              have hγlen : γ.length = L + 1 := (Finset.mem_filter.1 hγPL).2
              have hred := tree_reduce_path G hTx hu_ip hulen hγip hγlen
              have hpos := commonPrefLen_pos_of_head_eq (rtPre_props G hu).1
                ((mem_ipath_iff G).1 hγip).1
              have hdrop_eq : commonPrefLen u γ - 1 + 1 = commonPrefLen u γ := by omega
              dsimp only [φ]; rw [← hur, ← hdrop_eq]; exact hred.2.2.2.2.1
            have hinj : Set.InjOn φ (S_u : Set (List V)) := by
              intro γ₁ h1 γ₂ h2 heq
              have hlast1 := hlast γ₁ h1
              have hlast2 := hlast γ₂ h2
              exact hTx.2.2 γ₁ (Finset.mem_filter.1 h1).2.2 γ₂ (Finset.mem_filter.1 h2).2.2
                (by rw [← hlast1, heq, hlast2])
            have hTr_reg := isTree_to_treeReg G hTr hrow.lam_ok
            have hwvu := hwv_ok u hu hlive
            have hhb := hbField_sum_le_of_inj G hd hdeg hlo (by linarith) hB sl P hP hlam_nn hTr_reg
              hwvu.1 hwvu.2 hσ (L + 2 * j - a) S_u φ hmaps hinj hlast
            exact mul_le_mul_of_nonneg_left hhb (by positivity)
          · have hz : ∑ γ ∈ PL.filter (fun γ => a - (commonPrefLen u γ - 1) = j), |F u γ| ^ b = 0 :=
              Finset.sum_eq_zero fun γ _ => by simp [F, hlive, Real.zero_rpow hb0.ne']
            rw [hz, if_neg hlive]; simp
        calc (d : ℝ) ^ ((b - 1) * (L : ℝ)) * ∑ γ ∈ PL, |Sj j γ| ^ b
            ≤ (d : ℝ) ^ ((b - 1) * (L : ℝ)) *
                ∑ γ ∈ PL, ((d : ℝ) ^ j) ^ (b - 1) *
                  ∑ u ∈ (rtPre G a₀ x a).filter (fun u => a - (commonPrefLen u γ - 1) = j),
                    |F u γ| ^ b :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity)
          _ = (d : ℝ) ^ ((b - 1) * (L : ℝ)) * ((d : ℝ) ^ j) ^ (b - 1) *
                ∑ u ∈ rtPre G a₀ x a,
                  ∑ γ ∈ PL.filter (fun γ => a - (commonPrefLen u γ - 1) = j), |F u γ| ^ b := by
              rw [← Finset.mul_sum, hswap, mul_assoc]
          _ ≤ (d : ℝ) ^ ((b - 1) * (L : ℝ)) * ((d : ℝ) ^ j) ^ (b - 1) *
                ∑ u ∈ rtPre G a₀ x a, (((d : ℝ)⁻¹) ^ a) ^ b *
                  (if liveAt G d c0 W O R θ a₀ x u k then |M u| ^ b else 0) *
                  (CH * (d : ℝ) ^ (-((b - 1) * ((L + 2 * j - a : ℕ) : ℝ)))) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hu_inner) (by positivity)
          _ = ((d : ℝ) ^ (-(b - 1))) ^ j * CH *
                ∑ u ∈ rtPre G a₀ x a, ((d : ℝ)⁻¹) ^ a *
                  (if liveAt G d c0 W O R θ a₀ x u k then |M u| ^ b else 0) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ => ?_
              have hcan := pow_d_cancel_tree hd b hjle hL
              calc (d : ℝ) ^ ((b - 1) * (L : ℝ)) * ((d : ℝ) ^ j) ^ (b - 1) *
                    ((((d : ℝ)⁻¹) ^ a) ^ b *
                      (if liveAt G d c0 W O R θ a₀ x u k then |M u| ^ b else 0) *
                      (CH * (d : ℝ) ^ (-((b - 1) * ((L + 2 * j - a : ℕ) : ℝ)))))
                  = ((d : ℝ) ^ ((b - 1) * (L : ℝ)) * ((d : ℝ) ^ j) ^ (b - 1) *
                      (((d : ℝ)⁻¹) ^ a) ^ b *
                      (d : ℝ) ^ (-((b - 1) * ((L + 2 * j - a : ℕ) : ℝ)))) *
                    CH * (if liveAt G d c0 W O R θ a₀ x u k then |M u| ^ b else 0) := by ring
                _ = ((d : ℝ) ^ (-(b - 1))) ^ j * ((d : ℝ)⁻¹) ^ a * CH *
                      (if liveAt G d c0 W O R θ a₀ x u k then |M u| ^ b else 0) := by rw [hcan]
                _ = ((d : ℝ) ^ (-(b - 1))) ^ j * CH *
                      (((d : ℝ)⁻¹) ^ a *
                        (if liveAt G d c0 W O R θ a₀ x u k then |M u| ^ b else 0)) := by ring
          _ ≤ ((d : ℝ) ^ (-(b - 1))) ^ j * CH * CM :=
              mul_le_mul_of_nonneg_left hM_bd (by positivity)
          _ = ((d : ℝ) ^ (-(b - 1))) ^ j * (CH * CM) := by ring
      have hroot := Real.rpow_le_rpow
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) b))
        hS_b (one_div_pos.2 hb0).le
      have hlhs : ((d : ℝ) ^ ((b - 1) * (L : ℝ)) * ∑ γ ∈ PL, |Sj j γ| ^ b) ^ (1 / b) =
          (d : ℝ) ^ ((1 - 1 / b) * (L : ℝ)) * (∑ γ ∈ PL, |Sj j γ| ^ b) ^ (1 / b) := by
        rw [Real.mul_rpow (by positivity) (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) b),
          ← Real.rpow_mul hdpos.le]
        congr 2; field_simp [hb0.ne']
      have hrhs : (((d : ℝ) ^ (-(b - 1))) ^ j * (CH * CM)) ^ (1 / b) =
          ((d : ℝ) ^ (-(1 - 1 / b))) ^ j * (CH * CM) ^ (1 / b) := by
        rw [Real.mul_rpow (by positivity) (mul_nonneg hCH hCM),
          ← Real.rpow_natCast ((d : ℝ) ^ (-(b - 1))) j, ← Real.rpow_mul hdpos.le,
          ← Real.rpow_mul hdpos.le, ← Real.rpow_natCast ((d : ℝ) ^ (-(1 - 1 / b))) j,
          ← Real.rpow_mul hdpos.le]
        congr 2; field_simp [hb0.ne']
      rwa [hlhs, hrhs] at hroot
    · have hzero : ∀ γ ∈ PL, Sj j γ = 0 := by
        intro γ hγ
        refine Finset.sum_eq_zero fun u hu => ?_
        exfalso
        rw [Finset.mem_filter] at hu
        have hγlen : γ.length = L + 1 := (Finset.mem_filter.1 hγ).2
        have hle := commonPrefLen_le_right u γ
        omega
      have hsum0 : ∑ γ ∈ PL, |Sj j γ| ^ b = 0 :=
        Finset.sum_eq_zero fun γ hγ => by rw [hzero γ hγ, abs_zero, Real.zero_rpow hb0.ne']
      rw [hsum0, Real.zero_rpow (one_div_pos.2 hb0).ne', mul_zero]
      positivity
  have hr0 : 0 ≤ (d : ℝ) ^ (-(1 - 1 / b)) := by positivity
  have hr1 : (d : ℝ) ^ (-(1 - 1 / b)) < 1 := by
    refine Real.rpow_lt_one_of_one_lt_of_neg hd1 ?_
    have : 1 / b < 1 := (div_lt_one hb0).2 (by linarith)
    linarith
  calc (d : ℝ) ^ ((1 - 1 / b) * (L : ℝ)) * (∑ γ ∈ PL, |∑ u ∈ rtPre G a₀ x a, F u γ| ^ b) ^ (1 / b)
      ≤ (d : ℝ) ^ ((1 - 1 / b) * (L : ℝ)) *
          ∑ j ∈ range (a + 1), (∑ γ ∈ PL, |Sj j γ| ^ b) ^ (1 / b) :=
        mul_le_mul_of_nonneg_left hmink (by positivity)
    _ = ∑ j ∈ range (a + 1), (d : ℝ) ^ ((1 - 1 / b) * (L : ℝ)) * (∑ γ ∈ PL, |Sj j γ| ^ b) ^ (1 / b) :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ j ∈ range (a + 1), ((d : ℝ) ^ (-(1 - 1 / b))) ^ j * (CH * CM) ^ (1 / b) :=
        Finset.sum_le_sum hj_bound
    _ = (∑ j ∈ range (a + 1), ((d : ℝ) ^ (-(1 - 1 / b))) ^ j) * (CH * CM) ^ (1 / b) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ (1 - (d : ℝ) ^ (-(1 - 1 / b)))⁻¹ * (CH * CM) ^ (1 / b) :=
        mul_le_mul_of_nonneg_right (geom_sum_le_inv hr0 hr1 (a + 1)) (by positivity)

/-- Level-`L` `L^b` bound for the descendant differences (`BatTerm2`) via [J11] and [HB-BRIDGE]. -/
private lemma batTerm2_Lp_bound {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {b CH lamLo Cb c0 : ℝ} {K R : ℕ} (hb : 2 < b) (hCH : 0 ≤ CH) (hlo : 0 < lamLo)
    (hc0 : 0 < c0) (hR : 1 ≤ R)
    (hJ11 : J11Stmt d) (hB : HbBridgePosStmt d)
    (sl : Walks.SlotLabel G d) (P : HBProv d) (hP : HBValid d lamLo b CH P)
    {lam : V → ℝ} {O : Finset V} {W : V → ℝ} {a₀ x : V}
    (hrow : RowOK G d lamLo Cb lam O W a₀ x)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {k : ℕ} (hk : k < nBat R θ) {σ : V → Bool} (hσ : 0 < SCProb.hcMu G lam σ)
    (Cmult : ℝ) (hCmult : 0 ≤ Cmult)
    (hE2 : ∑ u' ∈ rtPre G a₀ x ((batAt R θ k).start + (batAt R θ k).len),
        ((d : ℝ)⁻¹) ^ ((batAt R θ k).start + (batAt R θ k).len) *
        (if okBef G d c0 W O R θ a₀ x u' (k + 1) then
          |Jm G d lam R θ a₀ x u' (batAt R θ k).blk σ *
            partP G d lam R θ a₀ x u' (blkStart θ (batAt R θ k).blk)
              ((batAt R θ k).start + (batAt R θ k).len) σ| ^ b
        else 0) ≤ Cmult)
    (L : ℕ) :
    (d : ℝ) ^ ((1 - 1 / b) * (L : ℝ)) *
      (∑ γ ∈ (Walks.pfrom G x).filter (fun γ => γ.length = L + 1),
        |∑ u ∈ rtPre G a₀ x (batAt R θ k).start, ((d : ℝ)⁻¹) ^ (batAt R θ k).start *
          (if liveAt G d c0 W O R θ a₀ x u k then
            liftG G (bInt G R θ a₀ x u k) x (fun ζ =>
              ∑ i ∈ Icc 1 (batAt R θ k).len, ∑ w ∈ extSet G a₀ x u i,
                dW G d lam R θ a₀ x u w k σ *
                  (-(1 - SCCutsPre.occB (vtx x w ((batAt R θ k).start + i - 1)) σ)) *
                  hbField G d sl P lam
                    (fwdSet G (vtx x w ((batAt R θ k).start + i - 1))
                      (vtx x w ((batAt R θ k).start + i)) ((batAt R θ k).dep - i))
                    (vtx x w ((batAt R θ k).start + i)) 1 (fun _ => 0) σ ζ) γ
          else 0)| ^ b) ^ (1 / b) ≤
      (1 - lamc d / (1 + lamc d))⁻¹ * (lamc d / (1 + lamc d))⁻¹ * (CH * Cmult) ^ (1 / b) := by
  set a := (batAt R θ k).start
  set l := (batAt R θ k).len
  set T := (batAt R θ k).dep
  set PL := (Walks.pfrom G x).filter (fun γ => γ.length = L + 1)
  set β := lamc d / (1 + lamc d) with hβ_def
  obtain ⟨hβ0, hβ1⟩ := betaStar_bounds hd
  have hb0 : 0 < b := by linarith
  have hb1 : 1 ≤ b := by linarith
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hlam_nn : ∀ v, 0 ≤ lam v := fun v => by
    rcases hrow.lam_ok v with h | h
    · rw [h]
    · exact hlo.le.trans h.1
  let Ti : ℕ → List V → ℝ := fun i γ =>
    ∑ w ∈ rtPre G a₀ x (a + i),
      ((d : ℝ)⁻¹) ^ a *
        (if liveAt G d c0 W O R θ a₀ x (w.take (a + 1)) k then
          liftG G (bInt G R θ a₀ x (w.take (a + 1)) k) x (fun ζ =>
            dW G d lam R θ a₀ x (w.take (a + 1)) w k σ *
              (-(1 - SCCutsPre.occB (vtx x w (a + i - 1)) σ)) *
              hbField G d sl P lam
                (fwdSet G (vtx x w (a + i - 1)) (vtx x w (a + i)) (T - i))
                (vtx x w (a + i)) 1 (fun _ => 0) σ ζ) γ
        else 0)
  have hrew_sum : ∀ γ,
      (∑ u ∈ rtPre G a₀ x a, ((d : ℝ)⁻¹) ^ a *
        (if liveAt G d c0 W O R θ a₀ x u k then
          liftG G (bInt G R θ a₀ x u k) x (fun ζ =>
            ∑ i ∈ Icc 1 l, ∑ w ∈ extSet G a₀ x u i,
              dW G d lam R θ a₀ x u w k σ *
                (-(1 - SCCutsPre.occB (vtx x w (a + i - 1)) σ)) *
                hbField G d sl P lam
                  (fwdSet G (vtx x w (a + i - 1)) (vtx x w (a + i)) (T - i))
                  (vtx x w (a + i)) 1 (fun _ => 0) σ ζ) γ
        else 0)) = ∑ i ∈ Icc 1 l, Ti i γ := by
    intro γ
    have h1 : ∀ u ∈ rtPre G a₀ x a,
        ((d : ℝ)⁻¹) ^ a *
          (if liveAt G d c0 W O R θ a₀ x u k then
            liftG G (bInt G R θ a₀ x u k) x (fun ζ =>
              ∑ i ∈ Icc 1 l, ∑ w ∈ extSet G a₀ x u i,
                dW G d lam R θ a₀ x u w k σ *
                  (-(1 - SCCutsPre.occB (vtx x w (a + i - 1)) σ)) *
                  hbField G d sl P lam
                    (fwdSet G (vtx x w (a + i - 1)) (vtx x w (a + i)) (T - i))
                    (vtx x w (a + i)) 1 (fun _ => 0) σ ζ) γ
          else 0) =
        ∑ i ∈ Icc 1 l, ∑ w ∈ extSet G a₀ x u i, ((d : ℝ)⁻¹) ^ a *
          (if liveAt G d c0 W O R θ a₀ x u k then
            liftG G (bInt G R θ a₀ x u k) x (fun ζ =>
              dW G d lam R θ a₀ x u w k σ *
                (-(1 - SCCutsPre.occB (vtx x w (a + i - 1)) σ)) *
                hbField G d sl P lam
                  (fwdSet G (vtx x w (a + i - 1)) (vtx x w (a + i)) (T - i))
                  (vtx x w (a + i)) 1 (fun _ => 0) σ ζ) γ
          else 0) := by
      intro u _
      by_cases hlive : liveAt G d c0 W O R θ a₀ x u k
      · simp only [if_pos hlive, liftG_sum, Finset.mul_sum]
      · simp [hlive]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [Ti]
    rw [sum_rtPre_split G a i]
    refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun w hw => ?_
    rw [((mem_extSet_iff G hu).1 hw).2]
  have hmink : (∑ γ ∈ PL, |∑ i ∈ Icc 1 l, Ti i γ| ^ b) ^ (1 / b) ≤
      ∑ i ∈ Icc 1 l, (∑ γ ∈ PL, |Ti i γ| ^ b) ^ (1 / b) := Lp_sum_le PL (Icc 1 l) Ti hb1
  have hE2_u : ∑ u ∈ rtPre G a₀ x a, ((d : ℝ)⁻¹) ^ a *
        (if liveAt G d c0 W O R θ a₀ x u k then
          ∑ u' ∈ extSet G a₀ x u l, ((d : ℝ)⁻¹) ^ l *
            |multB G d lam R θ a₀ x u k σ * partP G d lam R θ a₀ x u' a (a + l) σ| ^ b
        else 0) ≤ Cmult := by
    have heq : ∑ u ∈ rtPre G a₀ x a, ((d : ℝ)⁻¹) ^ a *
          (if liveAt G d c0 W O R θ a₀ x u k then
            ∑ u' ∈ extSet G a₀ x u l, ((d : ℝ)⁻¹) ^ l *
              |multB G d lam R θ a₀ x u k σ * partP G d lam R θ a₀ x u' a (a + l) σ| ^ b
          else 0) =
        ∑ u' ∈ rtPre G a₀ x (a + l), ((d : ℝ)⁻¹) ^ (a + l) *
          (if okBef G d c0 W O R θ a₀ x u' (k + 1) then
            |Jm G d lam R θ a₀ x u' (batAt R θ k).blk σ *
              partP G d lam R θ a₀ x u' (blkStart θ (batAt R θ k).blk) (a + l) σ| ^ b
          else 0) := by
      rw [sum_rtPre_split G a l]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hlu := (rtPre_props G hu).2.2.2.1
      have hkb := batAt_bounds hc0 hR hθ hk
      have hinner : ∀ u' ∈ extSet G a₀ x u l,
          ((d : ℝ)⁻¹) ^ a * (if liveAt G d c0 W O R θ a₀ x u k then
            ((d : ℝ)⁻¹) ^ l *
              |multB G d lam R θ a₀ x u k σ * partP G d lam R θ a₀ x u' a (a + l) σ| ^ b
          else 0) =
          ((d : ℝ)⁻¹) ^ (a + l) * (if okBef G d c0 W O R θ a₀ x u' (k + 1) then
            |Jm G d lam R θ a₀ x u' (batAt R θ k).blk σ *
              partP G d lam R θ a₀ x u' (blkStart θ (batAt R θ k).blk) (a + l) σ| ^ b
          else 0) := by
        intro u' hu'
        have hu'r := ((mem_extSet_iff G hu).1 hu').1
        have hlu' := (rtPre_props G hu'r).2.2.2.1
        have htk : u'.take (a + 1) = u.take (a + 1) := by
          rw [((mem_extSet_iff G hu).1 hu').2, List.take_of_length_le (by omega)]
        have hiff : okBef G d c0 W O R θ a₀ x u' (k + 1) ↔ liveAt G d c0 W O R θ a₀ x u k := by
          unfold okBef liveAt
          refine forall_congr' fun k' => ?_
          constructor
          · intro h hk'
            have hk'n : k' < nBat R θ := by omega
            have hst : (batAt R θ k').start ≤ a := by
              rw [← batEnd_lt R θ hk'n, show a = batEnd R θ k from (batEnd_lt R θ hk).symm]
              exact batEnd_mono hc0 hR hθ hk' (le_of_lt hk)
            exact (chkAt_iff_of_take_eq G hc0 hR hθ htk (by omega) (by omega) hk'n hst).1
              (h (by omega))
          · intro h hk'
            have hk'n : k' < nBat R θ := by omega
            have hst : (batAt R θ k').start ≤ a := by
              rw [← batEnd_lt R θ hk'n, show a = batEnd R θ k from (batEnd_lt R θ hk).symm]
              exact batEnd_mono hc0 hR hθ (by omega) (le_of_lt hk)
            exact (chkAt_iff_of_take_eq G hc0 hR hθ htk (by omega) (by omega) hk'n hst).2
              (h (by omega))
        rw [hiff, pow_add]
        split_ifs with hlive
        · have hmb : multB G d lam R θ a₀ x u k σ = multB G d lam R θ a₀ x u' k σ :=
            (multB_eq_of_take_eq G hc0 hR hθ htk (by omega) (by omega) hk le_rfl σ).symm
          have hpp : multB G d lam R θ a₀ x u' k σ * partP G d lam R θ a₀ x u' a (a + l) σ =
              Jm G d lam R θ a₀ x u' (batAt R θ k).blk σ *
                partP G d lam R θ a₀ x u' (blkStart θ (batAt R θ k).blk) (a + l) σ := by
            unfold multB partP
            rw [mul_assoc]
            have hun : Ico (blkStart θ (batAt R θ k).blk) a ∪ Ico a (a + l) =
                Ico (blkStart θ (batAt R θ k).blk) (a + l) := by
              ext s; simp only [Finset.mem_union, Finset.mem_Ico]; omega
            have hdisj : Disjoint (Ico (blkStart θ (batAt R θ k).blk) a) (Ico a (a + l)) := by
              rw [Finset.disjoint_left]; intro s h1 h2; rw [Finset.mem_Ico] at h1 h2; omega
            rw [← Finset.prod_union hdisj, hun]
          rw [hmb, hpp]; ring
        · ring
      rw [← Finset.sum_congr rfl hinner]
      by_cases hlive : liveAt G d c0 W O R θ a₀ x u k
      · simp [hlive, Finset.mul_sum]
      · simp [hlive]
    rwa [heq]
  have hi_bound : ∀ i ∈ Icc 1 l,
      (d : ℝ) ^ ((1 - 1 / b) * (L : ℝ)) * (∑ γ ∈ PL, |Ti i γ| ^ b) ^ (1 / b) ≤
        β ^ (l - i) * β⁻¹ * (CH * Cmult) ^ (1 / b) := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    by_cases hL : a + i ≤ L
    · have hTi_b : (d : ℝ) ^ ((b - 1) * (L : ℝ)) * ∑ γ ∈ PL, |Ti i γ| ^ b ≤
          β ^ (b * ((l - i : ℕ) : ℝ)) * β ^ (-b) * (CH * Cmult) := by
        have huniq : ∀ γ ∈ PL, ∀ w₁ ∈ rtPre G a₀ x (a + i), ∀ w₂ ∈ rtPre G a₀ x (a + i),
            (((d : ℝ)⁻¹) ^ a * (if liveAt G d c0 W O R θ a₀ x (w₁.take (a + 1)) k then
              liftG G (bInt G R θ a₀ x (w₁.take (a + 1)) k) x (fun ζ =>
                dW G d lam R θ a₀ x (w₁.take (a + 1)) w₁ k σ *
                  (-(1 - SCCutsPre.occB (vtx x w₁ (a + i - 1)) σ)) *
                  hbField G d sl P lam
                    (fwdSet G (vtx x w₁ (a + i - 1)) (vtx x w₁ (a + i)) (T - i))
                    (vtx x w₁ (a + i)) 1 (fun _ => 0) σ ζ) γ else 0)) ≠ 0 →
            (((d : ℝ)⁻¹) ^ a * (if liveAt G d c0 W O R θ a₀ x (w₂.take (a + 1)) k then
              liftG G (bInt G R θ a₀ x (w₂.take (a + 1)) k) x (fun ζ =>
                dW G d lam R θ a₀ x (w₂.take (a + 1)) w₂ k σ *
                  (-(1 - SCCutsPre.occB (vtx x w₂ (a + i - 1)) σ)) *
                  hbField G d sl P lam
                    (fwdSet G (vtx x w₂ (a + i - 1)) (vtx x w₂ (a + i)) (T - i))
                    (vtx x w₂ (a + i)) 1 (fun _ => 0) σ ζ) γ else 0)) ≠ 0 →
            w₁ = w₂ := by
          intro γ hγ w₁ hw₁ w₂ hw₂ hnz1 hnz2
          have hget : ∀ w ∈ rtPre G a₀ x (a + i),
              (((d : ℝ)⁻¹) ^ a * (if liveAt G d c0 W O R θ a₀ x (w.take (a + 1)) k then
                liftG G (bInt G R θ a₀ x (w.take (a + 1)) k) x (fun ζ =>
                  dW G d lam R θ a₀ x (w.take (a + 1)) w k σ *
                    (-(1 - SCCutsPre.occB (vtx x w (a + i - 1)) σ)) *
                    hbField G d sl P lam
                      (fwdSet G (vtx x w (a + i - 1)) (vtx x w (a + i)) (T - i))
                      (vtx x w (a + i)) 1 (fun _ => 0) σ ζ) γ else 0)) ≠ 0 →
              γ.take (a + i + 1) = w := by
            intro w hw hnz
            have hlive : liveAt G d c0 W O R θ a₀ x (w.take (a + 1)) k := by
              by_contra hnl; simp [hnl] at hnz
            have hu : w.take (a + 1) ∈ rtPre G a₀ x a := rtPre_take G hw (Nat.le_add_right a i)
            have hw_ext : w ∈ extSet G a₀ x (w.take (a + 1)) i :=
              (mem_extSet_iff G hu).2 ⟨hw, rfl⟩
            simp only [if_pos hlive] at hnz
            have hlift_nz : liftG G (bInt G R θ a₀ x (w.take (a + 1)) k) x _ γ ≠ 0 :=
              right_ne_zero_of_mul hnz
            unfold liftG at hlift_nz
            have hγip : γ ∈ ipath G (bInt G R θ a₀ x (w.take (a + 1)) k) x := by
              by_contra hnot
              have hnot' : ¬ (γ ∈ Walks.pfrom G x ∧ ∀ y ∈ γ, y ∈ bInt G R θ a₀ x (w.take (a + 1)) k) :=
                fun h => hnot (Finset.mem_filter.2 ⟨h.1, h.2⟩)
              rw [if_neg hnot'] at hlift_nz; exact hlift_nz rfl
            rw [if_pos ⟨(Finset.mem_filter.1 hγip).1, (Finset.mem_filter.1 hγip).2⟩] at hlift_nz
            have hhb_nz : hbField G d sl P lam
                (fwdSet G (vtx x w (a + i - 1)) (vtx x w (a + i)) (T - i))
                (vtx x w (a + i)) 1 (fun _ => 0) σ (γ.getLastD x) ≠ 0 :=
              right_ne_zero_of_mul hlift_nz
            have hlast_Fw : γ.getLastD x ∈
                fwdSet G (vtx x w (a + i - 1)) (vtx x w (a + i)) (T - i) := by
              by_contra hnot
              exact hhb_nz (hbField_eq_zero_of_not_mem G sl P lam _ _ 1 _ σ hnot)
            exact ((liveAt_desc_subtree G hc0 hR hθ hrow.dart hk hu hlive hi.1 hi.2 hw_ext).2
              γ hγip hlast_Fw).1
          exact (hget w₁ hw₁ hnz1).symm.trans (hget w₂ hw₂ hnz2)
        have hsum_eq : ∑ γ ∈ PL, |Ti i γ| ^ b =
            ∑ u ∈ rtPre G a₀ x a, ∑ w ∈ extSet G a₀ x u i,
              ∑ γ ∈ PL, |((d : ℝ)⁻¹) ^ a * (if liveAt G d c0 W O R θ a₀ x u k then
                liftG G (bInt G R θ a₀ x u k) x (fun ζ =>
                  dW G d lam R θ a₀ x u w k σ *
                    (-(1 - SCCutsPre.occB (vtx x w (a + i - 1)) σ)) *
                    hbField G d sl P lam
                      (fwdSet G (vtx x w (a + i - 1)) (vtx x w (a + i)) (T - i))
                      (vtx x w (a + i)) 1 (fun _ => 0) σ ζ) γ else 0)| ^ b := by
          have h1 : ∑ γ ∈ PL, |Ti i γ| ^ b =
              ∑ γ ∈ PL, ∑ w ∈ rtPre G a₀ x (a + i),
                |((d : ℝ)⁻¹) ^ a * (if liveAt G d c0 W O R θ a₀ x (w.take (a + 1)) k then
                  liftG G (bInt G R θ a₀ x (w.take (a + 1)) k) x (fun ζ =>
                    dW G d lam R θ a₀ x (w.take (a + 1)) w k σ *
                      (-(1 - SCCutsPre.occB (vtx x w (a + i - 1)) σ)) *
                      hbField G d sl P lam
                        (fwdSet G (vtx x w (a + i - 1)) (vtx x w (a + i)) (T - i))
                        (vtx x w (a + i)) 1 (fun _ => 0) σ ζ) γ else 0)| ^ b :=
            Finset.sum_congr rfl fun γ hγ => sum_abs_rpow_eq_of_at_most_one _ _ hb0 (huniq γ hγ)
          rw [h1, Finset.sum_comm, sum_rtPre_split G a i]
          refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun w hw =>
            Finset.sum_congr rfl fun γ _ => ?_
          rw [((mem_extSet_iff G hu).1 hw).2]
        have hw_inner : ∀ u ∈ rtPre G a₀ x a, ∀ w ∈ extSet G a₀ x u i,
            ∑ γ ∈ PL, |((d : ℝ)⁻¹) ^ a * (if liveAt G d c0 W O R θ a₀ x u k then
              liftG G (bInt G R θ a₀ x u k) x (fun ζ =>
                dW G d lam R θ a₀ x u w k σ *
                  (-(1 - SCCutsPre.occB (vtx x w (a + i - 1)) σ)) *
                  hbField G d sl P lam
                    (fwdSet G (vtx x w (a + i - 1)) (vtx x w (a + i)) (T - i))
                    (vtx x w (a + i)) 1 (fun _ => 0) σ ζ) γ else 0)| ^ b ≤
              (((d : ℝ)⁻¹) ^ a) ^ b * (if liveAt G d c0 W O R θ a₀ x u k then
                |dW G d lam R θ a₀ x u w k σ| ^ b else 0) *
                (CH * (d : ℝ) ^ (-((b - 1) * ((L - (a + i) : ℕ) : ℝ)))) := by
          intro u hu w hw
          by_cases hlive : liveAt G d c0 W O R θ a₀ x u k
          · simp_rw [if_pos hlive]
            set p_w := vtx x w (a + i - 1)
            set v_w := vtx x w (a + i)
            set F_w := fwdSet G p_w v_w (T - i)
            obtain ⟨hFw_tree, hsplit_w⟩ :=
              liveAt_desc_subtree G hc0 hR hθ hrow.dart hk hu hlive hi.1 hi.2 hw
            set S_w := PL.filter (fun γ => γ ∈ ipath G (bInt G R θ a₀ x u k) x ∧ γ.getLastD x ∈ F_w)
            have hocc_le : |-(1 - SCCutsPre.occB p_w σ)| ≤ 1 := by
              unfold SCCutsPre.occB; split_ifs <;> norm_num
            have hsum_le : ∑ γ ∈ PL, |((d : ℝ)⁻¹) ^ a *
                  liftG G (bInt G R θ a₀ x u k) x (fun ζ =>
                    dW G d lam R θ a₀ x u w k σ * (-(1 - SCCutsPre.occB p_w σ)) *
                      hbField G d sl P lam F_w v_w 1 (fun _ => 0) σ ζ) γ| ^ b ≤
                (((d : ℝ)⁻¹) ^ a) ^ b * |dW G d lam R θ a₀ x u w k σ| ^ b *
                  ∑ γ ∈ S_w, |hbField G d sl P lam F_w v_w 1 (fun _ => 0) σ (γ.getLastD x)| ^ b := by
              dsimp only [S_w]
              rw [Finset.mul_sum, Finset.sum_filter (s := PL)]
              refine Finset.sum_le_sum fun γ hγ => ?_
              have hγp : γ ∈ Walks.pfrom G x := (Finset.mem_filter.1 hγ).1
              by_cases hmem : γ ∈ ipath G (bInt G R θ a₀ x u k) x ∧ γ.getLastD x ∈ F_w
              · rw [if_pos hmem]
                have hlift : liftG G (bInt G R θ a₀ x u k) x (fun ζ =>
                    dW G d lam R θ a₀ x u w k σ * (-(1 - SCCutsPre.occB p_w σ)) *
                      hbField G d sl P lam F_w v_w 1 (fun _ => 0) σ ζ) γ =
                    dW G d lam R θ a₀ x u w k σ * (-(1 - SCCutsPre.occB p_w σ)) *
                      hbField G d sl P lam F_w v_w 1 (fun _ => 0) σ (γ.getLastD x) := by
                  unfold liftG; rw [if_pos ⟨hγp, ((mem_ipath_iff G).1 hmem.1).2.2.2⟩]
                rw [hlift, abs_mul, abs_mul, abs_mul,
                  abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((d : ℝ)⁻¹) ^ a),
                  Real.mul_rpow (by positivity) (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)),
                  Real.mul_rpow (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _),
                  Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
                have h1 : |-(1 - SCCutsPre.occB p_w σ)| ^ b ≤ 1 := by
                  calc |-(1 - SCCutsPre.occB p_w σ)| ^ b ≤ (1 : ℝ) ^ b :=
                        Real.rpow_le_rpow (abs_nonneg _) hocc_le hb0.le
                    _ = 1 := Real.one_rpow b
                have h2 : |dW G d lam R θ a₀ x u w k σ| ^ b * |-(1 - SCCutsPre.occB p_w σ)| ^ b ≤
                    |dW G d lam R θ a₀ x u w k σ| ^ b :=
                  mul_le_of_le_one_right (Real.rpow_nonneg (abs_nonneg _) b) h1
                have h3 : (((d : ℝ)⁻¹) ^ a) ^ b *
                      ((|dW G d lam R θ a₀ x u w k σ| ^ b * |-(1 - SCCutsPre.occB p_w σ)| ^ b) *
                        |hbField G d sl P lam F_w v_w 1 (fun _ => 0) σ (γ.getLastD x)| ^ b) ≤
                    (((d : ℝ)⁻¹) ^ a) ^ b *
                      (|dW G d lam R θ a₀ x u w k σ| ^ b *
                        |hbField G d sl P lam F_w v_w 1 (fun _ => 0) σ (γ.getLastD x)| ^ b) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (abs_nonneg _) b))
                    (by positivity)
                linarith
              · rw [if_neg hmem]
                by_cases hip : γ ∈ ipath G (bInt G R θ a₀ x u k) x
                · have hnotF : γ.getLastD x ∉ F_w := fun hF => hmem ⟨hip, hF⟩
                  have hhb0 := hbField_eq_zero_of_not_mem G sl P lam F_w v_w 1 (fun _ => 0) σ hnotF
                  unfold liftG
                  rw [if_pos ⟨hγp, ((mem_ipath_iff G).1 hip).2.2.2⟩]
                  dsimp only
                  rw [hhb0, mul_zero, mul_zero, abs_zero, Real.zero_rpow hb0.ne']
                · unfold liftG
                  rw [if_neg (fun h => hip (Finset.mem_filter.2 ⟨h.1, h.2⟩)), mul_zero, abs_zero,
                    Real.zero_rpow hb0.ne']
            let φ : List V → List V := fun γ => γ.drop (a + i)
            have hmaps : ∀ γ ∈ S_w, φ γ ∈ (ipath G F_w v_w).filter (fun η => η.length = (L - (a + i)) + 1) := by
              intro γ hγ
              rw [Finset.mem_filter] at hγ
              have hγlen : γ.length = L + 1 := (Finset.mem_filter.1 hγ.1).2
              have hsp := hsplit_w γ hγ.2.1 hγ.2.2
              rw [Finset.mem_filter]
              exact ⟨hsp.2.2.1, by rw [hsp.2.2.2.2.2, hγlen]; omega⟩
            have hlast : ∀ γ ∈ S_w, (φ γ).getLastD v_w = γ.getLastD x := fun γ hγ =>
              (hsplit_w γ (Finset.mem_filter.1 hγ).2.1 (Finset.mem_filter.1 hγ).2.2).2.2.2.1
            have hinj : Set.InjOn φ (S_w : Set (List V)) := by
              intro γ₁ h1 γ₂ h2 heq
              have hsp1 := hsplit_w γ₁ (Finset.mem_filter.1 h1).2.1 (Finset.mem_filter.1 h1).2.2
              have hsp2 := hsplit_w γ₂ (Finset.mem_filter.1 h2).2.1 (Finset.mem_filter.1 h2).2.2
              have ht1 : γ₁.take (a + i) = w.take (a + i) := by
                have := congrArg (List.take (a + i)) hsp1.1
                rwa [List.take_take, Nat.min_eq_left (by omega)] at this
              have ht2 : γ₂.take (a + i) = w.take (a + i) := by
                have := congrArg (List.take (a + i)) hsp2.1
                rwa [List.take_take, Nat.min_eq_left (by omega)] at this
              rw [← List.take_append_drop (a + i) γ₁, ← List.take_append_drop (a + i) γ₂,
                ht1, ht2, show γ₁.drop (a + i) = γ₂.drop (a + i) from heq]
            have hhb := hbField_sum_le_of_inj G hd hdeg hlo (by linarith) hB sl P hP hlam_nn
              (isTree_to_treeReg G hFw_tree hrow.lam_ok) (a0 := 1) (wv := fun _ => 0)
              (fun _ h => absurd rfl h) (by simp)
              hσ (L - (a + i)) S_w φ hmaps hinj hlast
            exact hsum_le.trans (mul_le_mul_of_nonneg_left hhb (by positivity))
          · simp [hlive, Real.zero_rpow hb0.ne']
        have hu_j11 : ∀ u ∈ rtPre G a₀ x a,
            (if liveAt G d c0 W O R θ a₀ x u k then
              ∑ w ∈ extSet G a₀ x u i, |dW G d lam R θ a₀ x u w k σ| ^ b else 0) ≤
              β ^ (-b) * β ^ (b * ((l - i : ℕ) : ℝ)) * (d : ℝ) ^ ((b - 1) * ((l - i : ℕ) : ℝ)) *
                ((((d : ℝ)⁻¹) ^ l) ^ b *
                  (if liveAt G d c0 W O R θ a₀ x u k then
                    ∑ u' ∈ extSet G a₀ x u l,
                      |multB G d lam R θ a₀ x u k σ * partP G d lam R θ a₀ x u' a (a + l) σ| ^ b
                  else 0)) := by
          intro u hu
          by_cases hlive : liveAt G d c0 W O R θ a₀ x u k
          · rw [if_pos hlive, if_pos hlive]
            have hj := (hJ11 b hb1 lamLo Cb c0 K hlo V G hdeg lam O W a₀ x hrow R hR θ hθ k hk
              u hu hlive σ hσ).2.1 i (Finset.mem_Icc.2 hi)
            have hcend : ∑ u' ∈ extSet G a₀ x u l, |cEnd G d lam R θ a₀ x u u' k σ| ^ b =
                (((d : ℝ)⁻¹) ^ l) ^ b * ∑ u' ∈ extSet G a₀ x u l,
                  |multB G d lam R θ a₀ x u k σ * partP G d lam R θ a₀ x u' a (a + l) σ| ^ b := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun u' _ => ?_
              unfold cEnd
              rw [mul_assoc, neg_mul, abs_neg, abs_mul,
                abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((d : ℝ)⁻¹) ^ l),
                Real.mul_rpow (by positivity) (abs_nonneg _)]
            rw [hcend] at hj; exact hj
          · simp [hlive]
        calc (d : ℝ) ^ ((b - 1) * (L : ℝ)) * ∑ γ ∈ PL, |Ti i γ| ^ b
            = (d : ℝ) ^ ((b - 1) * (L : ℝ)) * ∑ u ∈ rtPre G a₀ x a, ∑ w ∈ extSet G a₀ x u i,
                ∑ γ ∈ PL, _ := by rw [hsum_eq]
          _ ≤ (d : ℝ) ^ ((b - 1) * (L : ℝ)) * ∑ u ∈ rtPre G a₀ x a, ∑ w ∈ extSet G a₀ x u i,
                (((d : ℝ)⁻¹) ^ a) ^ b *
                  (if liveAt G d c0 W O R θ a₀ x u k then |dW G d lam R θ a₀ x u w k σ| ^ b else 0) *
                  (CH * (d : ℝ) ^ (-((b - 1) * ((L - (a + i) : ℕ) : ℝ)))) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun w hw => hw_inner u hu w hw)
                (by positivity)
          _ = (d : ℝ) ^ ((b - 1) * (L : ℝ)) * (((d : ℝ)⁻¹) ^ a) ^ b *
                (CH * (d : ℝ) ^ (-((b - 1) * ((L - (a + i) : ℕ) : ℝ)))) *
                ∑ u ∈ rtPre G a₀ x a, (if liveAt G d c0 W O R θ a₀ x u k then
                  ∑ w ∈ extSet G a₀ x u i, |dW G d lam R θ a₀ x u w k σ| ^ b else 0) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ => ?_
              by_cases hlive : liveAt G d c0 W O R θ a₀ x u k
              · simp only [if_pos hlive, Finset.mul_sum]
                exact Finset.sum_congr rfl fun w _ => by ring
              · simp [hlive]
          _ ≤ (d : ℝ) ^ ((b - 1) * (L : ℝ)) * (((d : ℝ)⁻¹) ^ a) ^ b *
                (CH * (d : ℝ) ^ (-((b - 1) * ((L - (a + i) : ℕ) : ℝ)))) *
                ∑ u ∈ rtPre G a₀ x a, β ^ (-b) * β ^ (b * ((l - i : ℕ) : ℝ)) *
                  (d : ℝ) ^ ((b - 1) * ((l - i : ℕ) : ℝ)) *
                  ((((d : ℝ)⁻¹) ^ l) ^ b *
                    (if liveAt G d c0 W O R θ a₀ x u k then
                      ∑ u' ∈ extSet G a₀ x u l,
                        |multB G d lam R θ a₀ x u k σ * partP G d lam R θ a₀ x u' a (a + l) σ| ^ b
                    else 0)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hu_j11) (by positivity)
          _ = β ^ (b * ((l - i : ℕ) : ℝ)) * β ^ (-b) * CH *
                ∑ u ∈ rtPre G a₀ x a, ((d : ℝ)⁻¹) ^ a *
                  (if liveAt G d c0 W O R θ a₀ x u k then
                    ∑ u' ∈ extSet G a₀ x u l, ((d : ℝ)⁻¹) ^ l *
                      |multB G d lam R θ a₀ x u k σ * partP G d lam R θ a₀ x u' a (a + l) σ| ^ b
                  else 0) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ => ?_
              have hcan := pow_d_cancel_desc hd b hi.2 hL
              by_cases hlive : liveAt G d c0 W O R θ a₀ x u k
              · simp only [if_pos hlive, Finset.mul_sum, pow_add] at hcan ⊢
                refine Finset.sum_congr rfl fun u' _ => ?_
                calc (d : ℝ) ^ ((b - 1) * (L : ℝ)) * (((d : ℝ)⁻¹) ^ a) ^ b *
                      (CH * (d : ℝ) ^ (-((b - 1) * ((L - (a + i) : ℕ) : ℝ)))) *
                      (β ^ (-b) * β ^ (b * ((l - i : ℕ) : ℝ)) *
                        (d : ℝ) ^ ((b - 1) * ((l - i : ℕ) : ℝ)) *
                        ((((d : ℝ)⁻¹) ^ l) ^ b *
                          |multB G d lam R θ a₀ x u k σ * partP G d lam R θ a₀ x u' a (a + l) σ| ^ b))
                    = ((d : ℝ) ^ ((b - 1) * (L : ℝ)) * (((d : ℝ)⁻¹) ^ a) ^ b *
                        (d : ℝ) ^ (-((b - 1) * ((L - (a + i) : ℕ) : ℝ))) *
                        (d : ℝ) ^ ((b - 1) * ((l - i : ℕ) : ℝ)) * (((d : ℝ)⁻¹) ^ l) ^ b) *
                      (β ^ (b * ((l - i : ℕ) : ℝ)) * β ^ (-b) * CH *
                        |multB G d lam R θ a₀ x u k σ * partP G d lam R θ a₀ x u' a (a + l) σ| ^ b) := by
                        ring
                  _ = (((d : ℝ)⁻¹) ^ a * ((d : ℝ)⁻¹) ^ l) *
                      (β ^ (b * ((l - i : ℕ) : ℝ)) * β ^ (-b) * CH *
                        |multB G d lam R θ a₀ x u k σ * partP G d lam R θ a₀ x u' a (a + l) σ| ^ b) := by
                        rw [hcan]
                  _ = _ := by ring
              · simp [hlive]
          _ ≤ β ^ (b * ((l - i : ℕ) : ℝ)) * β ^ (-b) * CH * Cmult :=
              mul_le_mul_of_nonneg_left hE2_u (by positivity)
          _ = β ^ (b * ((l - i : ℕ) : ℝ)) * β ^ (-b) * (CH * Cmult) := by ring
      have hroot := Real.rpow_le_rpow
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) b))
        hTi_b (one_div_pos.2 hb0).le
      have hlhs : ((d : ℝ) ^ ((b - 1) * (L : ℝ)) * ∑ γ ∈ PL, |Ti i γ| ^ b) ^ (1 / b) =
          (d : ℝ) ^ ((1 - 1 / b) * (L : ℝ)) * (∑ γ ∈ PL, |Ti i γ| ^ b) ^ (1 / b) := by
        rw [Real.mul_rpow (by positivity) (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) b),
          ← Real.rpow_mul hdpos.le]
        congr 2; field_simp [hb0.ne']
      have hrhs : (β ^ (b * ((l - i : ℕ) : ℝ)) * β ^ (-b) * (CH * Cmult)) ^ (1 / b) =
          β ^ (l - i) * β⁻¹ * (CH * Cmult) ^ (1 / b) := by
        rw [Real.mul_rpow (by positivity) (mul_nonneg hCH hCmult),
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hβ0.le, ← Real.rpow_mul hβ0.le,
          show b * ((l - i : ℕ) : ℝ) * (1 / b) = ((l - i : ℕ) : ℝ) by field_simp [hb0.ne'],
          show (-b) * (1 / b) = -1 by field_simp [hb0.ne'],
          Real.rpow_natCast, Real.rpow_neg_one]
      rwa [hlhs, hrhs] at hroot
    · have hzero : ∀ γ ∈ PL, Ti i γ = 0 := by
        intro γ hγ
        have hγlen : γ.length = L + 1 := (Finset.mem_filter.1 hγ).2
        refine Finset.sum_eq_zero fun w hw => ?_
        by_contra hnz
        have hlive : liveAt G d c0 W O R θ a₀ x (w.take (a + 1)) k := by
          by_contra hnl; simp [hnl] at hnz
        have hu : w.take (a + 1) ∈ rtPre G a₀ x a := rtPre_take G hw (Nat.le_add_right a i)
        have hw_ext : w ∈ extSet G a₀ x (w.take (a + 1)) i := (mem_extSet_iff G hu).2 ⟨hw, rfl⟩
        simp only [if_pos hlive] at hnz
        have hlift_nz : liftG G (bInt G R θ a₀ x (w.take (a + 1)) k) x _ γ ≠ 0 :=
          right_ne_zero_of_mul hnz
        unfold liftG at hlift_nz
        have hγip : γ ∈ ipath G (bInt G R θ a₀ x (w.take (a + 1)) k) x := by
          by_contra hnot
          rw [if_neg (fun h => hnot (Finset.mem_filter.2 ⟨h.1, h.2⟩))] at hlift_nz
          exact hlift_nz rfl
        rw [if_pos ⟨(Finset.mem_filter.1 hγip).1, (Finset.mem_filter.1 hγip).2⟩] at hlift_nz
        have hhb_nz := right_ne_zero_of_mul hlift_nz
        have hlast_Fw : γ.getLastD x ∈ fwdSet G (vtx x w (a + i - 1)) (vtx x w (a + i)) (T - i) := by
          by_contra hnot
          exact hhb_nz (hbField_eq_zero_of_not_mem G sl P lam _ _ 1 _ σ hnot)
        have hlen_ge := ((liveAt_desc_subtree G hc0 hR hθ hrow.dart hk hu hlive hi.1 hi.2 hw_ext).2
          γ hγip hlast_Fw).2.2.2.2.1
        omega
      have hsum0 : ∑ γ ∈ PL, |Ti i γ| ^ b = 0 :=
        Finset.sum_eq_zero fun γ hγ => by rw [hzero γ hγ, abs_zero, Real.zero_rpow hb0.ne']
      rw [hsum0, Real.zero_rpow (one_div_pos.2 hb0).ne', mul_zero]
      positivity
  have hgeom : ∑ i ∈ Icc 1 l, β ^ (l - i) ≤ (1 - β)⁻¹ := by
    have hbij : ∑ i ∈ Icc 1 l, β ^ (l - i) = ∑ r ∈ range l, β ^ r := by
      refine Finset.sum_bij (fun i _ => l - i) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
      · intro i₁ h1 i₂ h2 heq; rw [Finset.mem_Icc] at h1 h2; omega
      · intro r hr; rw [Finset.mem_range] at hr
        exact ⟨l - r, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    rw [hbij]; exact geom_sum_le_inv hβ0.le hβ1 l
  have heq_main : ∑ γ ∈ PL, |∑ u ∈ rtPre G a₀ x a, ((d : ℝ)⁻¹) ^ a *
        (if liveAt G d c0 W O R θ a₀ x u k then
          liftG G (bInt G R θ a₀ x u k) x (fun ζ =>
            ∑ i ∈ Icc 1 l, ∑ w ∈ extSet G a₀ x u i,
              dW G d lam R θ a₀ x u w k σ *
                (-(1 - SCCutsPre.occB (vtx x w (a + i - 1)) σ)) *
                hbField G d sl P lam
                  (fwdSet G (vtx x w (a + i - 1)) (vtx x w (a + i)) (T - i))
                  (vtx x w (a + i)) 1 (fun _ => 0) σ ζ) γ else 0)| ^ b =
      ∑ γ ∈ PL, |∑ i ∈ Icc 1 l, Ti i γ| ^ b :=
    Finset.sum_congr rfl fun γ _ => by rw [hrew_sum γ]
  rw [heq_main]
  calc (d : ℝ) ^ ((1 - 1 / b) * (L : ℝ)) * (∑ γ ∈ PL, |∑ i ∈ Icc 1 l, Ti i γ| ^ b) ^ (1 / b)
      ≤ (d : ℝ) ^ ((1 - 1 / b) * (L : ℝ)) * ∑ i ∈ Icc 1 l, (∑ γ ∈ PL, |Ti i γ| ^ b) ^ (1 / b) :=
        mul_le_mul_of_nonneg_left hmink (by positivity)
    _ = ∑ i ∈ Icc 1 l, (d : ℝ) ^ ((1 - 1 / b) * (L : ℝ)) * (∑ γ ∈ PL, |Ti i γ| ^ b) ^ (1 / b) :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ i ∈ Icc 1 l, β ^ (l - i) * β⁻¹ * (CH * Cmult) ^ (1 / b) := Finset.sum_le_sum hi_bound
    _ = (∑ i ∈ Icc 1 l, β ^ (l - i)) * (β⁻¹ * (CH * Cmult) ^ (1 / b)) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ (1 - β)⁻¹ * (β⁻¹ * (CH * Cmult) ^ (1 / b)) :=
        mul_le_mul_of_nonneg_right hgeom (by positivity)
    _ = (1 - β)⁻¹ * β⁻¹ * (CH * Cmult) ^ (1 / b) := by ring

/-- Level-`L` `L^b` bound for the final forward ball (`FinTerm`). -/
private lemma finTerm_Lp_bound {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {b CH lamLo Cb c0 : ℝ} {K R : ℕ} (hb : 2 < b) (hCH : 0 ≤ CH) (hlo : 0 < lamLo)
    (hc0 : 0 < c0) (hR : 1 ≤ R)
    (hB : HbBridgePosStmt d) (sl : Walks.SlotLabel G d) (P : HBProv d) (hP : HBValid d lamLo b CH P)
    {lam : V → ℝ} {O : Finset V} {W : V → ℝ} {a₀ x : V}
    (hrow : RowOK G d lamLo Cb lam O W a₀ x)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {σ : V → Bool} (hσ : 0 < SCProb.hcMu G lam σ)
    (Cmult : ℝ) (hCmult : 0 ≤ Cmult)
    (hE3 : ∑ u ∈ rtPre G a₀ x (totLen θ), ((d : ℝ)⁻¹) ^ (totLen θ) *
        (if okBef G d c0 W O R θ a₀ x u (nBat R θ) then |Jm G d lam R θ a₀ x u K σ| ^ b else 0) ≤
        Cmult)
    (L : ℕ) :
    (d : ℝ) ^ ((1 - 1 / b) * (L : ℝ)) *
      (∑ γ ∈ (Walks.pfrom G x).filter (fun γ => γ.length = L + 1),
        |∑ u ∈ rtPre G a₀ x (totLen θ), ((d : ℝ)⁻¹) ^ (totLen θ) *
          (if okBef G d c0 W O R θ a₀ x u (nBat R θ) ∧ chkFin G d c0 W O R θ a₀ x u then
            liftG G (u.toFinset ∪ finInt G R θ a₀ x u) x
              (fieldFin G d sl P lam R θ a₀ x u σ) γ
          else 0)| ^ b) ^ (1 / b) ≤
      (CH * Cmult) ^ (1 / b) := by
  set Ttot := totLen θ
  set PL := (Walks.pfrom G x).filter (fun γ => γ.length = L + 1)
  have hb0 : 0 < b := by linarith
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hlam_nn : ∀ v, 0 ≤ lam v := fun v => by
    rcases hrow.lam_ok v with h | h
    · rw [h]
    · exact hlo.le.trans h.1
  let g : List V → List V → ℝ := fun u γ =>
    ((d : ℝ)⁻¹) ^ Ttot *
      (if okBef G d c0 W O R θ a₀ x u (nBat R θ) ∧ chkFin G d c0 W O R θ a₀ x u then
        liftG G (u.toFinset ∪ finInt G R θ a₀ x u) x
          (fieldFin G d sl P lam R θ a₀ x u σ) γ
      else 0)
  by_cases hL : Ttot ≤ L
  · have huniq : ∀ γ ∈ PL, ∀ u₁ ∈ rtPre G a₀ x Ttot, ∀ u₂ ∈ rtPre G a₀ x Ttot,
        g u₁ γ ≠ 0 → g u₂ γ ≠ 0 → u₁ = u₂ := by
      intro γ hγ u₁ hu₁ u₂ hu₂ hnz1 hnz2
      have hget : ∀ u ∈ rtPre G a₀ x Ttot, g u γ ≠ 0 → γ.take (Ttot + 1) = u := by
        intro u hu hnz
        have hcond : okBef G d c0 W O R θ a₀ x u (nBat R θ) ∧ chkFin G d c0 W O R θ a₀ x u := by
          by_contra hnc; simp [g, hnc] at hnz
        simp only [g, if_pos hcond] at hnz
        have hlift_nz := right_ne_zero_of_mul hnz
        unfold liftG at hlift_nz
        have hγip : γ ∈ ipath G (u.toFinset ∪ finInt G R θ a₀ x u) x := by
          by_contra hnot
          rw [if_neg (fun h => hnot (Finset.mem_filter.2 ⟨h.1, h.2⟩))] at hlift_nz
          exact hlift_nz rfl
        rw [if_pos ⟨(Finset.mem_filter.1 hγip).1, (Finset.mem_filter.1 hγip).2⟩] at hlift_nz
        unfold fieldFin at hlift_nz
        have hhb_nz := right_ne_zero_of_mul hlift_nz
        have hlast_F : γ.getLastD x ∈ finInt G R θ a₀ x u := by
          by_contra hnot
          exact hhb_nz (hbField_eq_zero_of_not_mem G sl P lam _ _ 1 _ σ hnot)
        exact ((last_ball_tree G hc0 hR hθ hrow.dart hu hcond.1 hcond.2).2.2.2 γ hγip hlast_F).1
      exact (hget u₁ hu₁ hnz1).symm.trans (hget u₂ hu₂ hnz2)
    have hfin_b : (d : ℝ) ^ ((b - 1) * (L : ℝ)) * ∑ γ ∈ PL, |∑ u ∈ rtPre G a₀ x Ttot, g u γ| ^ b ≤
        CH * Cmult := by
      have hsum_eq : ∑ γ ∈ PL, |∑ u ∈ rtPre G a₀ x Ttot, g u γ| ^ b =
          ∑ u ∈ rtPre G a₀ x Ttot, ∑ γ ∈ PL, |g u γ| ^ b := by
        rw [Finset.sum_congr rfl (fun γ hγ => sum_abs_rpow_eq_of_at_most_one _ _ hb0 (huniq γ hγ)),
          Finset.sum_comm]
      have hu_inner : ∀ u ∈ rtPre G a₀ x Ttot,
          ∑ γ ∈ PL, |g u γ| ^ b ≤
            (((d : ℝ)⁻¹) ^ Ttot) ^ b *
              (if okBef G d c0 W O R θ a₀ x u (nBat R θ) then |Jm G d lam R θ a₀ x u K σ| ^ b else 0) *
              (CH * (d : ℝ) ^ (-((b - 1) * ((L - Ttot : ℕ) : ℝ)))) := by
        intro u hu
        by_cases hcond : okBef G d c0 W O R θ a₀ x u (nBat R θ) ∧ chkFin G d c0 W O R θ a₀ x u
        · rw [if_pos hcond.1]
          obtain ⟨hF_tree, _, _, hsplit_f⟩ := last_ball_tree G hc0 hR hθ hrow.dart hu hcond.1 hcond.2
          set F := finInt G R θ a₀ x u
          set v := vtx x u Ttot
          set S_u := PL.filter (fun γ => γ ∈ ipath G (u.toFinset ∪ F) x ∧ γ.getLastD x ∈ F)
          have hrew : ∑ γ ∈ PL, |g u γ| ^ b =
              (((d : ℝ)⁻¹) ^ Ttot) ^ b * |Jm G d lam R θ a₀ x u K σ| ^ b *
                ∑ γ ∈ S_u, |hbField G d sl P lam F v 1 (fun _ => 0) σ (γ.getLastD x)| ^ b := by
            dsimp only [S_u]
            rw [Finset.mul_sum, Finset.sum_filter (s := PL)]
            refine Finset.sum_congr rfl fun γ hγ => ?_
            have hγp : γ ∈ Walks.pfrom G x := (Finset.mem_filter.1 hγ).1
            by_cases hmem : γ ∈ ipath G (u.toFinset ∪ F) x ∧ γ.getLastD x ∈ F
            · rw [if_pos hmem]
              have hlift : liftG G (u.toFinset ∪ finInt G R θ a₀ x u) x
                  (fieldFin G d sl P lam R θ a₀ x u σ) γ =
                  -(Jm G d lam R θ a₀ x u K σ) * hbField G d sl P lam F v 1 (fun _ => 0) σ (γ.getLastD x) := by
                unfold liftG fieldFin
                rw [if_pos ⟨hγp, ((mem_ipath_iff G).1 hmem.1).2.2.2⟩]
              simp only [g, if_pos hcond, hlift, abs_mul, abs_neg,
                abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((d : ℝ)⁻¹) ^ Ttot)]
              rw [Real.mul_rpow (by positivity) (mul_nonneg (abs_nonneg _) (abs_nonneg _)),
                Real.mul_rpow (abs_nonneg _) (abs_nonneg _), mul_assoc]
            · rw [if_neg hmem]
              by_cases hip : γ ∈ ipath G (u.toFinset ∪ F) x
              · have hnotF : γ.getLastD x ∉ F := fun hF => hmem ⟨hip, hF⟩
                have hhb0 := hbField_eq_zero_of_not_mem G sl P lam F v 1 (fun _ => 0) σ hnotF
                simp only [g, if_pos hcond]
                unfold liftG fieldFin
                rw [if_pos ⟨hγp, ((mem_ipath_iff G).1 hip).2.2.2⟩, hhb0, mul_zero, mul_zero,
                  abs_zero, Real.zero_rpow hb0.ne']
              · simp only [g, if_pos hcond]
                unfold liftG
                rw [if_neg (fun h => hip (Finset.mem_filter.2 ⟨h.1, h.2⟩)), mul_zero, abs_zero,
                  Real.zero_rpow hb0.ne']
          rw [hrew]
          let φ : List V → List V := fun γ => γ.drop Ttot
          have hmaps : ∀ γ ∈ S_u, φ γ ∈ (ipath G F v).filter (fun η => η.length = (L - Ttot) + 1) := by
            intro γ hγ
            rw [Finset.mem_filter] at hγ
            have hγlen : γ.length = L + 1 := (Finset.mem_filter.1 hγ.1).2
            have hsp := hsplit_f γ hγ.2.1 hγ.2.2
            rw [Finset.mem_filter]
            exact ⟨hsp.2.1, by rw [hsp.2.2.2.2, hγlen]; omega⟩
          have hlast : ∀ γ ∈ S_u, (φ γ).getLastD v = γ.getLastD x := fun γ hγ =>
            (hsplit_f γ (Finset.mem_filter.1 hγ).2.1 (Finset.mem_filter.1 hγ).2.2).2.2.1
          have hinj : Set.InjOn φ (S_u : Set (List V)) := by
            intro γ₁ h1 γ₂ h2 heq
            have hsp1 := hsplit_f γ₁ (Finset.mem_filter.1 h1).2.1 (Finset.mem_filter.1 h1).2.2
            have hsp2 := hsplit_f γ₂ (Finset.mem_filter.1 h2).2.1 (Finset.mem_filter.1 h2).2.2
            have ht1 : γ₁.take Ttot = u.take Ttot := by
              have := congrArg (List.take Ttot) hsp1.1
              rwa [List.take_take, Nat.min_eq_left (by omega)] at this
            have ht2 : γ₂.take Ttot = u.take Ttot := by
              have := congrArg (List.take Ttot) hsp2.1
              rwa [List.take_take, Nat.min_eq_left (by omega)] at this
            rw [← List.take_append_drop Ttot γ₁, ← List.take_append_drop Ttot γ₂,
              ht1, ht2, show γ₁.drop Ttot = γ₂.drop Ttot from heq]
          have hhb := hbField_sum_le_of_inj G hd hdeg hlo (by linarith) hB sl P hP hlam_nn
            (isTree_to_treeReg G hF_tree hrow.lam_ok) (a0 := 1) (wv := fun _ => 0)
            (fun _ h => absurd rfl h) (by simp)
            hσ (L - Ttot) S_u φ hmaps hinj hlast
          exact mul_le_mul_of_nonneg_left hhb (by positivity)
        · have hz : ∑ γ ∈ PL, |g u γ| ^ b = 0 :=
            Finset.sum_eq_zero fun γ _ => by simp [g, hcond, Real.zero_rpow hb0.ne']
          rw [hz]
          refine mul_nonneg (mul_nonneg (by positivity) ?_) (by positivity)
          split_ifs <;> positivity
      calc (d : ℝ) ^ ((b - 1) * (L : ℝ)) * ∑ γ ∈ PL, |∑ u ∈ rtPre G a₀ x Ttot, g u γ| ^ b
          = (d : ℝ) ^ ((b - 1) * (L : ℝ)) * ∑ u ∈ rtPre G a₀ x Ttot, ∑ γ ∈ PL, |g u γ| ^ b := by
            rw [hsum_eq]
        _ ≤ (d : ℝ) ^ ((b - 1) * (L : ℝ)) * ∑ u ∈ rtPre G a₀ x Ttot,
              (((d : ℝ)⁻¹) ^ Ttot) ^ b *
                (if okBef G d c0 W O R θ a₀ x u (nBat R θ) then |Jm G d lam R θ a₀ x u K σ| ^ b else 0) *
                (CH * (d : ℝ) ^ (-((b - 1) * ((L - Ttot : ℕ) : ℝ)))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hu_inner) (by positivity)
        _ = CH * ∑ u ∈ rtPre G a₀ x Ttot, ((d : ℝ)⁻¹) ^ Ttot *
              (if okBef G d c0 W O R θ a₀ x u (nBat R θ) then |Jm G d lam R θ a₀ x u K σ| ^ b else 0) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => ?_
            have hcan := pow_d_cancel_fin hd b hL
            calc (d : ℝ) ^ ((b - 1) * (L : ℝ)) * ((((d : ℝ)⁻¹) ^ Ttot) ^ b *
                  (if okBef G d c0 W O R θ a₀ x u (nBat R θ) then |Jm G d lam R θ a₀ x u K σ| ^ b else 0) *
                  (CH * (d : ℝ) ^ (-((b - 1) * ((L - Ttot : ℕ) : ℝ)))))
                = ((d : ℝ) ^ ((b - 1) * (L : ℝ)) * (((d : ℝ)⁻¹) ^ Ttot) ^ b *
                    (d : ℝ) ^ (-((b - 1) * ((L - Ttot : ℕ) : ℝ)))) * CH *
                  (if okBef G d c0 W O R θ a₀ x u (nBat R θ) then |Jm G d lam R θ a₀ x u K σ| ^ b else 0) := by
                  ring
              _ = ((d : ℝ)⁻¹) ^ Ttot * CH *
                  (if okBef G d c0 W O R θ a₀ x u (nBat R θ) then |Jm G d lam R θ a₀ x u K σ| ^ b else 0) := by
                  rw [hcan]
              _ = _ := by ring
        _ ≤ CH * Cmult := mul_le_mul_of_nonneg_left hE3 hCH
    have hroot := Real.rpow_le_rpow
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) b))
      hfin_b (one_div_pos.2 hb0).le
    have hlhs : ((d : ℝ) ^ ((b - 1) * (L : ℝ)) * ∑ γ ∈ PL, |∑ u ∈ rtPre G a₀ x Ttot, g u γ| ^ b) ^ (1 / b) =
        (d : ℝ) ^ ((1 - 1 / b) * (L : ℝ)) * (∑ γ ∈ PL, |∑ u ∈ rtPre G a₀ x Ttot, g u γ| ^ b) ^ (1 / b) := by
      rw [Real.mul_rpow (by positivity) (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) b),
        ← Real.rpow_mul hdpos.le]
      congr 2; field_simp [hb0.ne']
    rwa [hlhs] at hroot
  · have hzero : ∀ γ ∈ PL, ∑ u ∈ rtPre G a₀ x Ttot, g u γ = 0 := by
      intro γ hγ
      have hγlen : γ.length = L + 1 := (Finset.mem_filter.1 hγ).2
      refine Finset.sum_eq_zero fun u hu => ?_
      by_contra hnz
      have hcond : okBef G d c0 W O R θ a₀ x u (nBat R θ) ∧ chkFin G d c0 W O R θ a₀ x u := by
        by_contra hnc; simp [g, hnc] at hnz
      simp only [g, if_pos hcond] at hnz
      have hlift_nz := right_ne_zero_of_mul hnz
      unfold liftG at hlift_nz
      have hγip : γ ∈ ipath G (u.toFinset ∪ finInt G R θ a₀ x u) x := by
        by_contra hnot
        rw [if_neg (fun h => hnot (Finset.mem_filter.2 ⟨h.1, h.2⟩))] at hlift_nz
        exact hlift_nz rfl
      rw [if_pos ⟨(Finset.mem_filter.1 hγip).1, (Finset.mem_filter.1 hγip).2⟩] at hlift_nz
      unfold fieldFin at hlift_nz
      have hhb_nz := right_ne_zero_of_mul hlift_nz
      have hlast_F : γ.getLastD x ∈ finInt G R θ a₀ x u := by
        by_contra hnot
        exact hhb_nz (hbField_eq_zero_of_not_mem G sl P lam _ _ 1 _ σ hnot)
      have hlen_ge := ((last_ball_tree G hc0 hR hθ hrow.dart hu hcond.1 hcond.2).2.2.2
        γ hγip hlast_F).2.2.2.1
      omega
    have hsum0 : ∑ γ ∈ PL, |∑ u ∈ rtPre G a₀ x Ttot, g u γ| ^ b = 0 :=
      Finset.sum_eq_zero fun γ hγ => by rw [hzero γ hγ, abs_zero, Real.zero_rpow hb0.ne']
    rw [hsum0, Real.zero_rpow (one_div_pos.2 hb0).ne', mul_zero]
    positivity

/-- Support and length bound for `rowCoefPar` at fixed parameters `θ ∈ parSet c0 K R`. -/
private lemma rowCoefPar_supp_len {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {lamLo Cb c0 : ℝ} {K : ℕ} (hc0 : 0 < c0) (hc0h : c0 ≤ 1 / 2)
    (sl : Walks.SlotLabel G d) (P : HBProv d)
    {lam : V → ℝ} {O : Finset V} {W : V → ℝ} {a₀ x : V}
    (hrow : RowOK G d lamLo Cb lam O W a₀ x)
    (hR2 : 2 ≤ Rsc G d c0 W x)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K (Rsc G d c0 W x))
    (γ : List V) (σ : V → Bool)
    (hnz : rowCoefPar G d sl P lam c0 W O (Rsc G d c0 W x) θ a₀ x γ σ ≠ 0) :
    γ ∈ Walks.pfrom G x ∧ γ.length ≤ (Bc c0 K + 3) * SCCutsPre.rx G d W x + 1 := by
  set R := Rsc G d c0 W x
  have hR1 : 1 ≤ R := by omega
  have hR_le_rx : R ≤ SCCutsPre.rx G d W x := by
    have h1 := Rsc_le_c0_mul_rx hd G hdeg hc0 hrow.W_nn x hR2
    have h2 : (R : ℝ) ≤ (SCCutsPre.rx G d W x : ℝ) := by
      have hrnn : (0 : ℝ) ≤ (SCCutsPre.rx G d W x : ℝ) := Nat.cast_nonneg _
      nlinarith
    exact_mod_cast h2
  have htot_le : totLen θ ≤ Bc c0 K * R := totLen_le_Bc hc0 hR1 hθ
  have hlen_of_bd : γ.length ≤ totLen θ + 3 * R → γ.length ≤ (Bc c0 K + 3) * SCCutsPre.rx G d W x + 1 := by
    intro hle
    have h1 : totLen θ + 3 * R ≤ (Bc c0 K + 3) * R := by
      have : (Bc c0 K + 3) * R = Bc c0 K * R + 3 * R := by ring
      omega
    have h2 : (Bc c0 K + 3) * R ≤ (Bc c0 K + 3) * SCCutsPre.rx G d W x :=
      Nat.mul_le_mul_left (Bc c0 K + 3) hR_le_rx
    omega
  unfold rowCoefPar at hnz
  by_cases h1 : (∑ k ∈ range (nBat R θ), ∑ u ∈ rtPre G a₀ x (batAt R θ k).start,
      ((d : ℝ)⁻¹) ^ (batAt R θ k).start *
        (if liveAt G d c0 W O R θ a₀ x u k then
          liftG G (bInt G R θ a₀ x u k) x (fieldBat G d sl P lam R θ a₀ x u k σ) γ else 0)) ≠ 0
  · obtain ⟨k, hk, hknz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    obtain ⟨u, hu, hunz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hknz
    have hlive : liveAt G d c0 W O R θ a₀ x u k := by by_contra hnl; simp [hnl] at hunz
    simp only [if_pos hlive] at hunz
    have hlift_nz := right_ne_zero_of_mul hunz
    unfold liftG at hlift_nz
    have hγip : γ ∈ ipath G (bInt G R θ a₀ x u k) x := by
      by_contra hnot
      rw [if_neg (fun h => hnot (Finset.mem_filter.2 ⟨h.1, h.2⟩))] at hlift_nz
      exact hlift_nz rfl
    have hlen := (liveAt_bInt_tree G hc0 hR1 hθ hrow.dart (Finset.mem_range.1 hk) hu hlive).2.2.2
      γ hγip
    exact ⟨(Finset.mem_filter.1 hγip).1, hlen_of_bd hlen⟩
  · have h2 : (∑ u ∈ rtPre G a₀ x (totLen θ), ((d : ℝ)⁻¹) ^ (totLen θ) *
        (if okBef G d c0 W O R θ a₀ x u (nBat R θ) ∧ chkFin G d c0 W O R θ a₀ x u then
          liftG G (u.toFinset ∪ finInt G R θ a₀ x u) x (fieldFin G d sl P lam R θ a₀ x u σ) γ
        else 0)) ≠ 0 := by
      intro h2z; push Not at h1; exact hnz (by rw [h1, h2z, add_zero])
    obtain ⟨u, hu, hunz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
    have hcond : okBef G d c0 W O R θ a₀ x u (nBat R θ) ∧ chkFin G d c0 W O R θ a₀ x u := by
      by_contra hnc; simp [hnc] at hunz
    simp only [if_pos hcond] at hunz
    have hlift_nz := right_ne_zero_of_mul hunz
    unfold liftG at hlift_nz
    have hγip : γ ∈ ipath G (u.toFinset ∪ finInt G R θ a₀ x u) x := by
      by_contra hnot
      rw [if_neg (fun h => hnot (Finset.mem_filter.2 ⟨h.1, h.2⟩))] at hlift_nz
      exact hlift_nz rfl
    have hlen := (last_ball_tree G hc0 hR1 hθ hrow.dart hu hcond.1 hcond.2).2.2.1 γ hγip
    exact ⟨(Finset.mem_filter.1 hγip).1, hlen_of_bd hlen⟩

end level_bounds

/-! ## Main theorem: [COEF-FORM] `coef_form_proof : CoefFormStmt d` -/

/-- [COEF-FORM] (`proof/batches.md:174-193`): level power and length bound of (P12) for one row. -/
theorem coef_form_proof {d : ℕ} (hd : 2 ≤ d) (hJ8 : J8Stmt d) (hJ9 : J9Stmt d) (hJ11 : J11Stmt d)
    (hB : HbBridgePosStmt d) : CoefFormStmt d := by
  classical
  intro b CH lamLo Cb hb hCH hlo hCb
  have hb0 : 0 < b := by linarith
  have hb1 : 1 ≤ b := by linarith
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  obtain ⟨c0s8, hc0s8, HJ8⟩ := hJ8 lamLo Cb hlo hCb
  refine ⟨min c0s8 (1 / 2), lt_min hc0s8 (by norm_num), fun c0 hc0 hc0s => ?_⟩
  have hc0_8 : c0 ≤ c0s8 := hc0s.trans (min_le_left _ _)
  have hc0_h : c0 ≤ 1 / 2 := hc0s.trans (min_le_right _ _)
  obtain ⟨ρ, κ, hρ0, hρ1, hκ, HJ8_K⟩ := HJ8 c0 hc0 hc0_8
  obtain ⟨δ₀, C9, hδ₀, hC9, hJ9_b⟩ := hJ9 b hb0
  obtain ⟨Cs, hCs0, hCs⟩ := SCAng.sand_width hd
  set C7 : ℝ := Cs / (1 - (d : ℝ)⁻¹) with hC7_def
  have hqpos : 0 < 1 - (d : ℝ)⁻¹ := by
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have : (d : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by positivity) hd2
    linarith
  have hC7_nn : 0 ≤ C7 := div_nonneg hCs0 hqpos.le
  set Mreq : ℝ := max (C7 / min δ₀ (1 / 2)) (2 * b * (|alphaJ d| + |betaJ d|) * C7) with hMreq_def
  have hMreq_nn : 0 ≤ Mreq := le_max_of_le_left (div_nonneg hC7_nn (le_min hδ₀.le (by norm_num)))
  intro K
  obtain ⟨C8, hC8, HJ8_at⟩ := HJ8_K K
  set R0s : ℕ := max 2 (⌈Mreq ^ 2⌉₊ + 1)
  refine ⟨R0s, fun R0 hR0 => ?_⟩
  set CJ8 : ℝ := 1 + C8 * (1 + κ⁻¹)
  set Cbat : ℝ := 4 * Real.exp (2 * C9 * ((d : ℝ) + 1) * C7 ^ 2)
  set Cmult : ℝ := CJ8 ^ (((K + 1 : ℕ) : ℝ) * b) * ((2 : ℝ) ^ K) ^ b * Cbat ^ (K * nbMax c0)
  set β := lamc d / (1 + lamc d)
  obtain ⟨hβ0, hβ1⟩ := betaStar_bounds hd
  set rD : ℝ := (d : ℝ) ^ (-(1 - 1 / b))
  have hrD_lt : rD < 1 := by
    refine Real.rpow_lt_one_of_one_lt_of_neg hd1 ?_
    have : 1 / b < 1 := (div_lt_one hb0).2 (by linarith)
    linarith
  have hCmult_nn : 0 ≤ Cmult := by
    have h1 : 0 ≤ CJ8 := by positivity
    have h2 : 0 ≤ Cbat := by positivity
    positivity
  set Cone : ℝ :=
    (1 - rD)⁻¹ * (CH * ((2 : ℝ) ^ b * Cmult)) ^ (1 / b) +
    (1 - β)⁻¹ * β⁻¹ * (CH * Cmult) ^ (1 / b) +
    (1 - rD)⁻¹ * (CH * (β ^ (-b) * Cmult)) ^ (1 / b)
  set Cfin : ℝ := (CH * Cmult) ^ (1 / b)
  set Ctot : ℝ := ((K * nbMax c0 : ℕ) : ℝ) * Cone + Cfin
  have hCone_nn : 0 ≤ Cone := by
    have h1 : 0 < 1 - rD := by linarith
    have h2 : 0 < 1 - β := by linarith
    positivity
  have hCtot_nn : 0 ≤ Ctot := by positivity
  refine ⟨Bc c0 K + 3, Ctot ^ b, by positivity, ?_⟩
  intro V _ _ G _ hdeg sl P hP lam O W a₀ x hrow σ hσ ()
  set R := Rsc G d c0 W x with hR_def
  by_cases hRlt : R < R0
  · refine ⟨fun γ hnz => by simp [rowCoef, hR_def.symm, hRlt] at hnz, fun L => ?_⟩
    have h0 : ∑ γ ∈ (Walks.pfrom G x).filter (fun γ => γ.length = L + 1),
        ((d : ℝ)⁻¹) ^ L * |(d : ℝ) ^ L * rowCoef G d sl P lam c0 K R0 W O a₀ x γ σ| ^ b = 0 :=
      Finset.sum_eq_zero fun γ _ => by
        simp [rowCoef, hR_def.symm, hRlt, Real.zero_rpow hb0.ne']
    rw [h0]; positivity
  · have hRge : R0 ≤ R := not_lt.1 hRlt
    have hR2 : 2 ≤ R := (le_max_left 2 _).trans (hR0.trans hRge)
    have hR1 : 1 ≤ R := by omega
    have hR_sqrt : Mreq ≤ Real.sqrt R := by
      have hceil : Mreq ^ 2 ≤ (R : ℝ) := by
        have h1 : ⌈Mreq ^ 2⌉₊ ≤ R := by omega
        exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
      have hsq := Real.sqrt_le_sqrt hceil
      rwa [Real.sqrt_sq hMreq_nn] at hsq
    have hRpos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
    have hRsqrt_pos : 0 < Real.sqrt R := Real.sqrt_pos.2 hRpos
    have hR_small : C7 / Real.sqrt R ≤ min δ₀ (1 / 2) := by
      have hmin_pos : 0 < min δ₀ (1 / 2) := lt_min hδ₀ (by norm_num)
      have h1 : C7 / min δ₀ (1 / 2) ≤ Real.sqrt R := (le_max_left _ _).trans hR_sqrt
      rw [div_le_iff₀ hRsqrt_pos]
      rw [div_le_iff₀ hmin_pos] at h1
      linarith
    have hR_H : b * (|alphaJ d| + |betaJ d|) * (C7 / Real.sqrt R) ≤ 1 / 2 := by
      have h1 : 2 * b * (|alphaJ d| + |betaJ d|) * C7 ≤ Real.sqrt R :=
        (le_max_right _ _).trans hR_sqrt
      have h2 : b * (|alphaJ d| + |betaJ d|) * (C7 / Real.sqrt R) =
          (2 * b * (|alphaJ d| + |betaJ d|) * C7) / (2 * Real.sqrt R) := by
        field_simp [hRsqrt_pos.ne']
      rw [h2, div_le_iff₀ (by positivity)]
      linarith
    have hlam_nn : ∀ v, 0 ≤ lam v := fun v => by
      rcases hrow.lam_ok v with h | h
      · rw [h]
      · exact hlo.le.trans h.1
    have hrow_eq : ∀ γ, rowCoef G d sl P lam c0 K R0 W O a₀ x γ σ =
        avgPar c0 K R (fun θ => rowCoefPar G d sl P lam c0 W O R θ a₀ x γ σ) := fun γ => by
      unfold rowCoef; rw [if_neg hRlt]
    -- Part 1: support and length bound
    refine ⟨fun γ hnz => ?_, fun L => ?_⟩
    · dsimp only at hnz
      rw [hrow_eq γ] at hnz
      unfold avgPar at hnz
      obtain ⟨θ, hθ, hθnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hnz)
      exact rowCoefPar_supp_len G hd hdeg hc0 hc0_h sl P hrow hR2 hθ γ σ hθnz
    -- Part 2: level-`L` power bound (per `θ`, then Jensen over `parSet`)
    · set PL := (Walks.pfrom G x).filter (fun γ => γ.length = L + 1)
      have hper_theta : ∀ θ ∈ parSet c0 K R,
          (d : ℝ) ^ ((b - 1) * (L : ℝ)) *
            ∑ γ ∈ PL, |rowCoefPar G d sl P lam c0 W O R θ a₀ x γ σ| ^ b ≤ Ctot ^ b := by
        intro θ hθ
        have hJ8_inst := HJ8_at V G hdeg lam O W a₀ x hrow
        have hmult : ∀ m h_cur, m ≤ nBat R θ → h_cur ≤ K →
            blkStart θ h_cur ≤ batEnd R θ m → batEnd R θ m ≤ blkStart θ (h_cur + 1) →
            ∑ u ∈ rtPre G a₀ x (batEnd R θ m), ((d : ℝ)⁻¹) ^ (batEnd R θ m) *
              (if okBef G d c0 W O R θ a₀ x u m then
                |Jm G d lam R θ a₀ x u h_cur σ *
                  partP G d lam R θ a₀ x u (blkStart θ h_cur) (batEnd R θ m) σ| ^ b
              else 0) ≤ Cmult :=
          fun m h_cur hm hh hlo_b hhi_b =>
            mult_rpow_bound G hd hdeg hb1 hc0 hρ0 hρ1 hκ hC8 hδ₀ hC9 hCs0 hCs hJ9_b hrow hR1
              hR_small hR_H hJ8_inst hθ hm hh hlo_b hhi_b hσ
        let BatF : ℕ → List V → ℝ := fun k γ =>
          ∑ u ∈ rtPre G a₀ x (batAt R θ k).start, ((d : ℝ)⁻¹) ^ (batAt R θ k).start *
            (if liveAt G d c0 W O R θ a₀ x u k then
              liftG G (bInt G R θ a₀ x u k) x (fieldBat G d sl P lam R θ a₀ x u k σ) γ else 0)
        let FinF : List V → ℝ := fun γ =>
          ∑ u ∈ rtPre G a₀ x (totLen θ), ((d : ℝ)⁻¹) ^ (totLen θ) *
            (if okBef G d c0 W O R θ a₀ x u (nBat R θ) ∧ chkFin G d c0 W O R θ a₀ x u then
              liftG G (u.toFinset ∪ finInt G R θ a₀ x u) x (fieldFin G d sl P lam R θ a₀ x u σ) γ
            else 0)
        have hBat_bd : ∀ k ∈ range (nBat R θ),
            (d : ℝ) ^ ((1 - 1 / b) * (L : ℝ)) * (∑ γ ∈ PL, |BatF k γ| ^ b) ^ (1 / b) ≤ Cone := by
          intro k hk
          rw [Finset.mem_range] at hk
          set a := (batAt R θ k).start
          set l := (batAt R θ k).len
          have hkb := batAt_bounds hc0 hR1 hθ hk
          let F1 : List V → ℝ := fun γ =>
            ∑ u ∈ rtPre G a₀ x a, ((d : ℝ)⁻¹) ^ a *
              (if liveAt G d c0 W O R θ a₀ x u k then
                liftG G (bInt G R θ a₀ x u k) x (fun ζ => (-(multB G d lam R θ a₀ x u k σ) * 2) *
                  hbField G d sl P lam (bInt G R θ a₀ x u k) (vtx x u a) (1 / 2)
                    (fun y => if y = prd a₀ u a then
                      SCCutsPre.sRow (SCProb.hcMu G lam) (prd a₀ u a) (vtx x u a) / 2 else 0) σ ζ) γ
              else 0)
          let F2 : List V → ℝ := fun γ =>
            ∑ u ∈ rtPre G a₀ x a, ((d : ℝ)⁻¹) ^ a *
              (if liveAt G d c0 W O R θ a₀ x u k then
                liftG G (bInt G R θ a₀ x u k) x (fun ζ =>
                  ∑ i ∈ Icc 1 l, ∑ w ∈ extSet G a₀ x u i,
                    dW G d lam R θ a₀ x u w k σ *
                      (-(1 - SCCutsPre.occB (vtx x w (a + i - 1)) σ)) *
                      hbField G d sl P lam
                        (fwdSet G (vtx x w (a + i - 1)) (vtx x w (a + i)) ((batAt R θ k).dep - i))
                        (vtx x w (a + i)) 1 (fun _ => 0) σ ζ) γ
              else 0)
          let F3 : List V → ℝ := fun γ =>
            ∑ u ∈ rtPre G a₀ x a, ((d : ℝ)⁻¹) ^ a *
              (if liveAt G d c0 W O R θ a₀ x u k then
                liftG G (bInt G R θ a₀ x u k) x (fun ζ => dRoot G d lam R θ a₀ x u k σ *
                  hbField G d sl P lam (bInt G R θ a₀ x u k) (vtx x u a) 1 (fun _ => 0) σ ζ) γ
              else 0)
          have hBat_eq : ∀ γ, BatF k γ = (F1 γ + F2 γ) + F3 γ := by
            intro γ
            dsimp only [BatF, F1, F2, F3]
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun u _ => ?_
            by_cases hlive : liveAt G d c0 W O R θ a₀ x u k
            · simp only [if_pos hlive]
              unfold fieldBat
              rw [liftG_add, liftG_add]; ring
            · simp [hlive]
          have htri : (∑ γ ∈ PL, |BatF k γ| ^ b) ^ (1 / b) ≤
              (∑ γ ∈ PL, |F1 γ| ^ b) ^ (1 / b) + (∑ γ ∈ PL, |F2 γ| ^ b) ^ (1 / b) +
                (∑ γ ∈ PL, |F3 γ| ^ b) ^ (1 / b) := by
            have h123 := Real.Lp_add_le PL (fun γ => F1 γ + F2 γ) F3 hb1
            have h12 := Real.Lp_add_le PL F1 F2 hb1
            have heq : ∑ γ ∈ PL, |BatF k γ| ^ b = ∑ γ ∈ PL, |(F1 γ + F2 γ) + F3 γ| ^ b :=
              Finset.sum_congr rfl fun γ _ => by rw [hBat_eq γ]
            rw [heq]; linarith
          -- Bound F1
          have hE1 : ∑ u ∈ rtPre G a₀ x a, ((d : ℝ)⁻¹) ^ a *
              (if liveAt G d c0 W O R θ a₀ x u k then |-(multB G d lam R θ a₀ x u k σ) * 2| ^ b else 0) ≤
              (2 : ℝ) ^ b * Cmult := by
            have hM1 := hmult k (batAt R θ k).blk (le_of_lt hk) (le_of_lt hkb.2.2.2.2.1)
              (by rw [batEnd_lt R θ hk]; exact hkb.2.2.2.2.2.1)
              (by rw [batEnd_lt R θ hk]; omega)
            rw [batEnd_lt R θ hk] at hM1
            calc ∑ u ∈ rtPre G a₀ x a, ((d : ℝ)⁻¹) ^ a *
                  (if liveAt G d c0 W O R θ a₀ x u k then
                    |-(multB G d lam R θ a₀ x u k σ) * 2| ^ b else 0)
                ≤ (2 : ℝ) ^ b * ∑ u ∈ rtPre G a₀ x a, ((d : ℝ)⁻¹) ^ a *
                  (if okBef G d c0 W O R θ a₀ x u k then |multB G d lam R θ a₀ x u k σ| ^ b else 0) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_le_sum fun u _ => ?_
                  by_cases hlive : liveAt G d c0 W O R θ a₀ x u k
                  · have hok : okBef G d c0 W O R θ a₀ x u k := fun k' hk' => hlive k' (by omega)
                    rw [if_pos hlive, if_pos hok, abs_mul, abs_neg,
                      show |(2 : ℝ)| = 2 by norm_num,
                      Real.mul_rpow (abs_nonneg _) (by positivity)]
                    ring_nf; exact le_rfl
                  · rw [if_neg hlive, mul_zero]
                    refine mul_nonneg (by positivity) (mul_nonneg (by positivity) ?_)
                    split_ifs <;> positivity
              _ ≤ (2 : ℝ) ^ b * Cmult := mul_le_mul_of_nonneg_left hM1 (by positivity)
          have hF1_bd : (d : ℝ) ^ ((1 - 1 / b) * (L : ℝ)) * (∑ γ ∈ PL, |F1 γ| ^ b) ^ (1 / b) ≤
              (1 - rD)⁻¹ * (CH * ((2 : ℝ) ^ b * Cmult)) ^ (1 / b) :=
            tree_bat_term_Lp_bound G hd hdeg hb hCH hlo hc0 hR1 hB sl P hP hrow hθ hk hσ
              (fun u => -(multB G d lam R θ a₀ x u k σ) * 2) (1 / 2)
              (fun u y => if y = prd a₀ u a then
                SCCutsPre.sRow (SCProb.hcMu G lam) (prd a₀ u a) (vtx x u a) / 2 else 0)
              ((2 : ℝ) ^ b * Cmult) (by positivity)
              (fun u hu _ => by
                have hadj_u := rtPre_adj_prd_vtx G hrow.dart hu le_rfl
                have hsr := sRow_bounds G hlam_nn hadj_u
                refine ⟨fun y hy => ?_, ?_⟩
                · by_cases hyeq : y = prd a₀ u a
                  · subst hyeq; exact hadj_u.symm
                  · simp [hyeq] at hy
                · have hsum_w : ∑ y : V, |if y = prd a₀ u a then
                      SCCutsPre.sRow (SCProb.hcMu G lam) (prd a₀ u a) (vtx x u a) / 2 else 0| =
                      |SCCutsPre.sRow (SCProb.hcMu G lam) (prd a₀ u a) (vtx x u a) / 2| := by
                    rw [Finset.sum_eq_single (prd a₀ u a)]
                    · simp
                    · intro y _ hne; simp [hne]
                    · intro h; exact absurd (Finset.mem_univ _) h
                  rw [hsum_w, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
                    abs_of_nonneg (div_nonneg hsr.1 (by norm_num))]
                  linarith [hsr.2])
              hE1 L
          -- Bound F2
          have hE2_raw : ∑ u' ∈ rtPre G a₀ x (a + l), ((d : ℝ)⁻¹) ^ (a + l) *
              (if okBef G d c0 W O R θ a₀ x u' (k + 1) then
                |Jm G d lam R θ a₀ x u' (batAt R θ k).blk σ *
                  partP G d lam R θ a₀ x u' (blkStart θ (batAt R θ k).blk) (a + l) σ| ^ b
              else 0) ≤ Cmult := by
            have hM2 := hmult (k + 1) (batAt R θ k).blk (by omega) (le_of_lt hkb.2.2.2.2.1)
              (by rw [batEnd_succ hc0 hR1 hθ hk]; omega)
              (by rw [batEnd_succ hc0 hR1 hθ hk]; exact hkb.2.2.2.2.2.2)
            rwa [batEnd_succ hc0 hR1 hθ hk] at hM2
          have hF2_bd : (d : ℝ) ^ ((1 - 1 / b) * (L : ℝ)) * (∑ γ ∈ PL, |F2 γ| ^ b) ^ (1 / b) ≤
              (1 - β)⁻¹ * β⁻¹ * (CH * Cmult) ^ (1 / b) :=
            batTerm2_Lp_bound G hd hdeg hb hCH hlo hc0 hR1 hJ11 hB sl P hP hrow hθ hk hσ
              Cmult hCmult_nn hE2_raw L
          -- Bound F3
          have hE3_root : ∑ u ∈ rtPre G a₀ x a, ((d : ℝ)⁻¹) ^ a *
              (if liveAt G d c0 W O R θ a₀ x u k then |dRoot G d lam R θ a₀ x u k σ| ^ b else 0) ≤
              β ^ (-b) * Cmult := by
            have hpt_r : ∀ u ∈ rtPre G a₀ x a,
                (if liveAt G d c0 W O R θ a₀ x u k then |dRoot G d lam R θ a₀ x u k σ| ^ b else 0) ≤
                β ^ (-b) * (if liveAt G d c0 W O R θ a₀ x u k then
                  ∑ u' ∈ extSet G a₀ x u l, ((d : ℝ)⁻¹) ^ l *
                    |multB G d lam R θ a₀ x u k σ * partP G d lam R θ a₀ x u' a (a + l) σ| ^ b
                else 0) := by
              intro u hu
              by_cases hlive : liveAt G d c0 W O R θ a₀ x u k
              · rw [if_pos hlive, if_pos hlive]
                have hj := (hJ11 b hb1 lamLo Cb c0 K hlo V G hdeg lam O W a₀ x hrow R hR1 θ hθ k hk
                  u hu hlive σ hσ).2.2
                have hβl : β ^ l ≤ 1 := pow_le_one₀ hβ0.le hβ1.le
                have hr_le : |dRoot G d lam R θ a₀ x u k σ| ≤
                    β⁻¹ * ∑ u' ∈ extSet G a₀ x u l, |cEnd G d lam R θ a₀ x u u' k σ| := by
                  calc |dRoot G d lam R θ a₀ x u k σ|
                      ≤ β⁻¹ * β ^ l * ∑ u' ∈ extSet G a₀ x u l, |cEnd G d lam R θ a₀ x u u' k σ| := hj
                    _ ≤ β⁻¹ * 1 * ∑ u' ∈ extSet G a₀ x u l, |cEnd G d lam R θ a₀ x u u' k σ| := by
                        gcongr
                    _ = β⁻¹ * ∑ u' ∈ extSet G a₀ x u l, |cEnd G d lam R θ a₀ x u u' k σ| := by ring
                have hcard_le : ((extSet G a₀ x u l).card : ℝ) ≤ (d : ℝ) ^ l := by
                  exact_mod_cast card_extSet_le G hdeg hrow.dart hu l
                have hcend_eq : ∀ u' ∈ extSet G a₀ x u l,
                    |cEnd G d lam R θ a₀ x u u' k σ| ^ b =
                      (((d : ℝ)⁻¹) ^ l) ^ b *
                        |multB G d lam R θ a₀ x u k σ * partP G d lam R θ a₀ x u' a (a + l) σ| ^ b := by
                  intro u' _; unfold cEnd
                  rw [mul_assoc, neg_mul, abs_neg, abs_mul,
                    abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((d : ℝ)⁻¹) ^ l),
                    Real.mul_rpow (by positivity) (abs_nonneg _)]
                have hdl : ((d : ℝ) ^ l) ^ (b - 1) * (((d : ℝ)⁻¹) ^ l) ^ b = ((d : ℝ)⁻¹) ^ l := by
                  rw [inv_pow, ← Real.rpow_natCast (d : ℝ) l, ← Real.rpow_neg hdpos.le,
                    ← Real.rpow_mul hdpos.le, ← Real.rpow_mul hdpos.le, ← Real.rpow_add hdpos]
                  congr 1; ring
                have hβinv : (β⁻¹) ^ b = β ^ (-b) := by
                  rw [Real.inv_rpow hβ0.le, Real.rpow_neg hβ0.le]
                calc |dRoot G d lam R θ a₀ x u k σ| ^ b
                    ≤ (β⁻¹ * ∑ u' ∈ extSet G a₀ x u l, |cEnd G d lam R θ a₀ x u u' k σ|) ^ b :=
                      Real.rpow_le_rpow (abs_nonneg _) hr_le hb0.le
                  _ = β ^ (-b) * (∑ u' ∈ extSet G a₀ x u l, |cEnd G d lam R θ a₀ x u u' k σ|) ^ b := by
                      rw [Real.mul_rpow (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _), hβinv]
                  _ ≤ β ^ (-b) * (((extSet G a₀ x u l).card : ℝ) ^ (b - 1) *
                        ∑ u' ∈ extSet G a₀ x u l, |cEnd G d lam R θ a₀ x u u' k σ| ^ b) :=
                      mul_le_mul_of_nonneg_left (Real.rpow_sum_le_const_mul_sum_rpow _ _ hb1) (by positivity)
                  _ ≤ β ^ (-b) * (((d : ℝ) ^ l) ^ (b - 1) *
                        ∑ u' ∈ extSet G a₀ x u l, |cEnd G d lam R θ a₀ x u u' k σ| ^ b) := by
                      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_
                        (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) b)) (by positivity)
                      exact Real.rpow_le_rpow (Nat.cast_nonneg _) hcard_le (by linarith)
                  _ = β ^ (-b) * ∑ u' ∈ extSet G a₀ x u l, ((d : ℝ)⁻¹) ^ l *
                        |multB G d lam R θ a₀ x u k σ * partP G d lam R θ a₀ x u' a (a + l) σ| ^ b := by
                      congr 1
                      rw [Finset.mul_sum]
                      refine Finset.sum_congr rfl fun u' hu' => ?_
                      rw [hcend_eq u' hu', ← mul_assoc, hdl]
              · simp [hlive]
            have hE2_u : ∑ u ∈ rtPre G a₀ x a, ((d : ℝ)⁻¹) ^ a *
                (if liveAt G d c0 W O R θ a₀ x u k then
                  ∑ u' ∈ extSet G a₀ x u l, ((d : ℝ)⁻¹) ^ l *
                    |multB G d lam R θ a₀ x u k σ * partP G d lam R θ a₀ x u' a (a + l) σ| ^ b
                else 0) ≤ Cmult := by
              have heq : ∑ u ∈ rtPre G a₀ x a, ((d : ℝ)⁻¹) ^ a *
                    (if liveAt G d c0 W O R θ a₀ x u k then
                      ∑ u' ∈ extSet G a₀ x u l, ((d : ℝ)⁻¹) ^ l *
                        |multB G d lam R θ a₀ x u k σ * partP G d lam R θ a₀ x u' a (a + l) σ| ^ b
                    else 0) =
                  ∑ u' ∈ rtPre G a₀ x (a + l), ((d : ℝ)⁻¹) ^ (a + l) *
                    (if okBef G d c0 W O R θ a₀ x u' (k + 1) then
                      |Jm G d lam R θ a₀ x u' (batAt R θ k).blk σ *
                        partP G d lam R θ a₀ x u' (blkStart θ (batAt R θ k).blk) (a + l) σ| ^ b
                    else 0) := by
                rw [sum_rtPre_split G a l]
                refine Finset.sum_congr rfl fun u hu => ?_
                have hlu := (rtPre_props G hu).2.2.2.1
                have hinner : ∀ u' ∈ extSet G a₀ x u l,
                    ((d : ℝ)⁻¹) ^ a * (if liveAt G d c0 W O R θ a₀ x u k then
                      ((d : ℝ)⁻¹) ^ l *
                        |multB G d lam R θ a₀ x u k σ * partP G d lam R θ a₀ x u' a (a + l) σ| ^ b
                    else 0) =
                    ((d : ℝ)⁻¹) ^ (a + l) * (if okBef G d c0 W O R θ a₀ x u' (k + 1) then
                      |Jm G d lam R θ a₀ x u' (batAt R θ k).blk σ *
                        partP G d lam R θ a₀ x u' (blkStart θ (batAt R θ k).blk) (a + l) σ| ^ b
                    else 0) := by
                  intro u' hu'
                  have hu'r := ((mem_extSet_iff G hu).1 hu').1
                  have hlu' := (rtPre_props G hu'r).2.2.2.1
                  have htk : u'.take (a + 1) = u.take (a + 1) := by
                    rw [((mem_extSet_iff G hu).1 hu').2, List.take_of_length_le (by omega)]
                  have hiff : okBef G d c0 W O R θ a₀ x u' (k + 1) ↔ liveAt G d c0 W O R θ a₀ x u k := by
                    unfold okBef liveAt
                    refine forall_congr' fun k' => ?_
                    constructor
                    · intro h hk'
                      have hk'n : k' < nBat R θ := by omega
                      have hst : (batAt R θ k').start ≤ a := by
                        rw [← batEnd_lt R θ hk'n, show a = batEnd R θ k from (batEnd_lt R θ hk).symm]
                        exact batEnd_mono hc0 hR1 hθ hk' (le_of_lt hk)
                      exact (chkAt_iff_of_take_eq G hc0 hR1 hθ htk (by omega) (by omega) hk'n hst).1
                        (h (by omega))
                    · intro h hk'
                      have hk'n : k' < nBat R θ := by omega
                      have hst : (batAt R θ k').start ≤ a := by
                        rw [← batEnd_lt R θ hk'n, show a = batEnd R θ k from (batEnd_lt R θ hk).symm]
                        exact batEnd_mono hc0 hR1 hθ (by omega) (le_of_lt hk)
                      exact (chkAt_iff_of_take_eq G hc0 hR1 hθ htk (by omega) (by omega) hk'n hst).2
                        (h (by omega))
                  rw [hiff, pow_add]
                  split_ifs with hlive
                  · have hmb : multB G d lam R θ a₀ x u k σ = multB G d lam R θ a₀ x u' k σ :=
                      (multB_eq_of_take_eq G hc0 hR1 hθ htk (by omega) (by omega) hk le_rfl σ).symm
                    have hpp : multB G d lam R θ a₀ x u' k σ * partP G d lam R θ a₀ x u' a (a + l) σ =
                        Jm G d lam R θ a₀ x u' (batAt R θ k).blk σ *
                          partP G d lam R θ a₀ x u' (blkStart θ (batAt R θ k).blk) (a + l) σ := by
                      unfold multB partP; rw [mul_assoc]
                      have hun : Ico (blkStart θ (batAt R θ k).blk) a ∪ Ico a (a + l) =
                          Ico (blkStart θ (batAt R θ k).blk) (a + l) := by
                        ext s; simp only [Finset.mem_union, Finset.mem_Ico]; omega
                      have hdisj : Disjoint (Ico (blkStart θ (batAt R θ k).blk) a) (Ico a (a + l)) := by
                        rw [Finset.disjoint_left]; intro s h1 h2; rw [Finset.mem_Ico] at h1 h2; omega
                      rw [← Finset.prod_union hdisj, hun]
                    rw [hmb, hpp]; ring
                  · ring
                rw [← Finset.sum_congr rfl hinner]
                by_cases hlive : liveAt G d c0 W O R θ a₀ x u k
                · simp [hlive, Finset.mul_sum]
                · simp [hlive]
              rwa [heq]
            calc ∑ u ∈ rtPre G a₀ x a, ((d : ℝ)⁻¹) ^ a *
                  (if liveAt G d c0 W O R θ a₀ x u k then |dRoot G d lam R θ a₀ x u k σ| ^ b else 0)
                ≤ ∑ u ∈ rtPre G a₀ x a, ((d : ℝ)⁻¹) ^ a *
                  (β ^ (-b) * (if liveAt G d c0 W O R θ a₀ x u k then
                    ∑ u' ∈ extSet G a₀ x u l, ((d : ℝ)⁻¹) ^ l *
                      |multB G d lam R θ a₀ x u k σ * partP G d lam R θ a₀ x u' a (a + l) σ| ^ b
                  else 0)) :=
                  Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hpt_r u hu) (by positivity)
              _ = β ^ (-b) * ∑ u ∈ rtPre G a₀ x a, ((d : ℝ)⁻¹) ^ a *
                  (if liveAt G d c0 W O R θ a₀ x u k then
                    ∑ u' ∈ extSet G a₀ x u l, ((d : ℝ)⁻¹) ^ l *
                      |multB G d lam R θ a₀ x u k σ * partP G d lam R θ a₀ x u' a (a + l) σ| ^ b
                  else 0) := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
              _ ≤ β ^ (-b) * Cmult := mul_le_mul_of_nonneg_left hE2_u (by positivity)
          have hF3_bd : (d : ℝ) ^ ((1 - 1 / b) * (L : ℝ)) * (∑ γ ∈ PL, |F3 γ| ^ b) ^ (1 / b) ≤
              (1 - rD)⁻¹ * (CH * (β ^ (-b) * Cmult)) ^ (1 / b) :=
            tree_bat_term_Lp_bound G hd hdeg hb hCH hlo hc0 hR1 hB sl P hP hrow hθ hk hσ
              (fun u => dRoot G d lam R θ a₀ x u k σ) 1 (fun _ _ => 0)
              (β ^ (-b) * Cmult) (by positivity)
              (fun _ _ _ => ⟨fun _ h => absurd rfl h, by simp⟩) hE3_root L
          calc (d : ℝ) ^ ((1 - 1 / b) * (L : ℝ)) * (∑ γ ∈ PL, |BatF k γ| ^ b) ^ (1 / b)
              ≤ (d : ℝ) ^ ((1 - 1 / b) * (L : ℝ)) *
                  ((∑ γ ∈ PL, |F1 γ| ^ b) ^ (1 / b) + (∑ γ ∈ PL, |F2 γ| ^ b) ^ (1 / b) +
                    (∑ γ ∈ PL, |F3 γ| ^ b) ^ (1 / b)) :=
                mul_le_mul_of_nonneg_left htri (by positivity)
            _ = (d : ℝ) ^ ((1 - 1 / b) * (L : ℝ)) * (∑ γ ∈ PL, |F1 γ| ^ b) ^ (1 / b) +
                (d : ℝ) ^ ((1 - 1 / b) * (L : ℝ)) * (∑ γ ∈ PL, |F2 γ| ^ b) ^ (1 / b) +
                (d : ℝ) ^ ((1 - 1 / b) * (L : ℝ)) * (∑ γ ∈ PL, |F3 γ| ^ b) ^ (1 / b) := by ring
            _ ≤ Cone := by linarith
        have hE3_fin : ∑ u ∈ rtPre G a₀ x (totLen θ), ((d : ℝ)⁻¹) ^ (totLen θ) *
            (if okBef G d c0 W O R θ a₀ x u (nBat R θ) then |Jm G d lam R θ a₀ x u K σ| ^ b else 0) ≤
            Cmult := by
          have hM3 := hmult (nBat R θ) K le_rfl le_rfl
            (by rw [batEnd_nBat]; rfl)
            (by rw [batEnd_nBat]; exact blkStart_mono θ (Nat.le_succ K))
          rw [batEnd_nBat] at hM3
          have hpart1 : ∀ u, partP G d lam R θ a₀ x u (blkStart θ K) (totLen θ) σ = 1 := fun u => by
            unfold partP totLen; simp
          simpa [hpart1] using hM3
        have hFin_bd : (d : ℝ) ^ ((1 - 1 / b) * (L : ℝ)) * (∑ γ ∈ PL, |FinF γ| ^ b) ^ (1 / b) ≤ Cfin :=
          finTerm_Lp_bound G hd hdeg hb hCH hlo hc0 hR1 hB sl P hP hrow hθ hσ Cmult hCmult_nn
            hE3_fin L
        have hLp_par : (d : ℝ) ^ ((1 - 1 / b) * (L : ℝ)) *
            (∑ γ ∈ PL, |rowCoefPar G d sl P lam c0 W O R θ a₀ x γ σ| ^ b) ^ (1 / b) ≤ Ctot := by
          have hadd := Real.Lp_add_le PL (fun γ => ∑ k ∈ range (nBat R θ), BatF k γ) FinF hb1
          have hbat_sum := Lp_sum_le PL (range (nBat R θ)) BatF hb1
          have hnb_le : (nBat R θ : ℝ) ≤ ((K * nbMax c0 : ℕ) : ℝ) := by
            exact_mod_cast nBat_le hc0 hR1 hθ
          calc (d : ℝ) ^ ((1 - 1 / b) * (L : ℝ)) *
                (∑ γ ∈ PL, |rowCoefPar G d sl P lam c0 W O R θ a₀ x γ σ| ^ b) ^ (1 / b)
              ≤ (d : ℝ) ^ ((1 - 1 / b) * (L : ℝ)) *
                  ((∑ γ ∈ PL, |∑ k ∈ range (nBat R θ), BatF k γ| ^ b) ^ (1 / b) +
                    (∑ γ ∈ PL, |FinF γ| ^ b) ^ (1 / b)) :=
                mul_le_mul_of_nonneg_left hadd (by positivity)
            _ ≤ (d : ℝ) ^ ((1 - 1 / b) * (L : ℝ)) *
                  ((∑ k ∈ range (nBat R θ), (∑ γ ∈ PL, |BatF k γ| ^ b) ^ (1 / b)) +
                    (∑ γ ∈ PL, |FinF γ| ^ b) ^ (1 / b)) := by gcongr
            _ = (∑ k ∈ range (nBat R θ),
                  (d : ℝ) ^ ((1 - 1 / b) * (L : ℝ)) * (∑ γ ∈ PL, |BatF k γ| ^ b) ^ (1 / b)) +
                (d : ℝ) ^ ((1 - 1 / b) * (L : ℝ)) * (∑ γ ∈ PL, |FinF γ| ^ b) ^ (1 / b) := by
                rw [mul_add, Finset.mul_sum]
            _ ≤ (∑ _k ∈ range (nBat R θ), Cone) + Cfin :=
                add_le_add (Finset.sum_le_sum hBat_bd) hFin_bd
            _ = (nBat R θ : ℝ) * Cone + Cfin := by simp
            _ ≤ Ctot := by
                dsimp only [Ctot]
                gcongr
        have hpow_b := Real.rpow_le_rpow (by positivity) hLp_par hb0.le
        have hlhs : ((d : ℝ) ^ ((1 - 1 / b) * (L : ℝ)) *
              (∑ γ ∈ PL, |rowCoefPar G d sl P lam c0 W O R θ a₀ x γ σ| ^ b) ^ (1 / b)) ^ b =
            (d : ℝ) ^ ((b - 1) * (L : ℝ)) *
              ∑ γ ∈ PL, |rowCoefPar G d sl P lam c0 W O R θ a₀ x γ σ| ^ b := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hdpos.le,
            rpow_one_div_mul_self (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) b) hb0]
          congr 2; field_simp [hb0.ne']
        rwa [hlhs] at hpow_b
      -- Average over `θ ∈ parSet c0 K R` by Jensen
      have hne_par : (parSet c0 K R).Nonempty := parSet_nonempty hc0 hc0_h hR1
      have hcard_pos : (0 : ℝ) < ((parSet c0 K R).card : ℝ) := by
        exact_mod_cast hne_par.card_pos
      have hjensen : ∀ γ ∈ PL,
          |rowCoef G d sl P lam c0 K R0 W O a₀ x γ σ| ^ b ≤
            ((parSet c0 K R).card : ℝ)⁻¹ *
              ∑ θ ∈ parSet c0 K R, |rowCoefPar G d sl P lam c0 W O R θ a₀ x γ σ| ^ b := by
        intro γ _
        rw [hrow_eq γ]; unfold avgPar
        rw [abs_mul, abs_of_pos (inv_pos.2 hcard_pos),
          Real.mul_rpow (inv_pos.2 hcard_pos).le (abs_nonneg _)]
        have h1 := rpow_abs_sum_le (parSet c0 K R)
          (fun θ => rowCoefPar G d sl P lam c0 W O R θ a₀ x γ σ) hb1
        have hpow_c : (((parSet c0 K R).card : ℝ)⁻¹) ^ b *
            ((parSet c0 K R).card : ℝ) ^ (b - 1) = ((parSet c0 K R).card : ℝ)⁻¹ := by
          rw [Real.inv_rpow hcard_pos.le, ← Real.rpow_neg hcard_pos.le,
            ← Real.rpow_add hcard_pos, show -b + (b - 1) = -1 by ring, Real.rpow_neg_one]
        calc (((parSet c0 K R).card : ℝ)⁻¹) ^ b *
              |∑ θ ∈ parSet c0 K R, rowCoefPar G d sl P lam c0 W O R θ a₀ x γ σ| ^ b
            ≤ (((parSet c0 K R).card : ℝ)⁻¹) ^ b *
                (((parSet c0 K R).card : ℝ) ^ (b - 1) *
                  ∑ θ ∈ parSet c0 K R, |rowCoefPar G d sl P lam c0 W O R θ a₀ x γ σ| ^ b) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (((parSet c0 K R).card : ℝ)⁻¹ ^ b * ((parSet c0 K R).card : ℝ) ^ (b - 1)) *
                ∑ θ ∈ parSet c0 K R, |rowCoefPar G d sl P lam c0 W O R θ a₀ x γ σ| ^ b := by ring
          _ = ((parSet c0 K R).card : ℝ)⁻¹ *
                ∑ θ ∈ parSet c0 K R, |rowCoefPar G d sl P lam c0 W O R θ a₀ x γ σ| ^ b := by
              rw [hpow_c]
      have hrew_lev : ∑ γ ∈ PL, ((d : ℝ)⁻¹) ^ L *
            |(d : ℝ) ^ L * rowCoef G d sl P lam c0 K R0 W O a₀ x γ σ| ^ b =
          (d : ℝ) ^ ((b - 1) * (L : ℝ)) *
            ∑ γ ∈ PL, |rowCoef G d sl P lam c0 K R0 W O a₀ x γ σ| ^ b := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun γ _ => level_term_eq hd b L _
      rw [hrew_lev]
      calc (d : ℝ) ^ ((b - 1) * (L : ℝ)) *
            ∑ γ ∈ PL, |rowCoef G d sl P lam c0 K R0 W O a₀ x γ σ| ^ b
          ≤ (d : ℝ) ^ ((b - 1) * (L : ℝ)) *
              ∑ γ ∈ PL, ((parSet c0 K R).card : ℝ)⁻¹ *
                ∑ θ ∈ parSet c0 K R, |rowCoefPar G d sl P lam c0 W O R θ a₀ x γ σ| ^ b :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hjensen) (by positivity)
        _ = ((parSet c0 K R).card : ℝ)⁻¹ * ∑ θ ∈ parSet c0 K R,
              (d : ℝ) ^ ((b - 1) * (L : ℝ)) *
                ∑ γ ∈ PL, |rowCoefPar G d sl P lam c0 W O R θ a₀ x γ σ| ^ b := by
            have h1 : (d : ℝ) ^ ((b - 1) * (L : ℝ)) *
                  ∑ γ ∈ PL, ((parSet c0 K R).card : ℝ)⁻¹ *
                    ∑ θ ∈ parSet c0 K R, |rowCoefPar G d sl P lam c0 W O R θ a₀ x γ σ| ^ b =
                ((parSet c0 K R).card : ℝ)⁻¹ *
                  ((d : ℝ) ^ ((b - 1) * (L : ℝ)) *
                    ∑ γ ∈ PL, ∑ θ ∈ parSet c0 K R,
                      |rowCoefPar G d sl P lam c0 W O R θ a₀ x γ σ| ^ b) := by
              rw [← Finset.mul_sum]; ring
            rw [h1, Finset.sum_comm, Finset.mul_sum]
        _ ≤ ((parSet c0 K R).card : ℝ)⁻¹ * ∑ _θ ∈ parSet c0 K R, Ctot ^ b :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_theta) (by positivity)
        _ = ((parSet c0 K R).card : ℝ)⁻¹ * (((parSet c0 K R).card : ℝ) * Ctot ^ b) := by simp
        _ = Ctot ^ b := by rw [← mul_assoc, inv_mul_cancel₀ hcard_pos.ne', one_mul]

end CritFPTAS.SCBatches.N
