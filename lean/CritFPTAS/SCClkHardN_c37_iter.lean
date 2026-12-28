import CritFPTAS.SCClkHardDefs

/-!
# CLOCKS-HARD node `c37_iter` (proof; obligation `scclkhard`, round 0)

Proves the frozen statement `SCClkHard.C37IterStmt` (`SCClkHardDefs.lean`, frozen sha256
`97f3f8a2960432259d41bd8377f6d143664dd137fe081fed99a1b5dc7afea8a8`; node `c37_iter` of
`SCClkHardNodes.lean`). Imports only the sorry-free definitions module.

Source: clocks.md §10.1, "Both `S` and `ℓ` start at zero. Integrating up to `α` gives (C37)."
Discrete form: with the weighted sums `R_k = Σ_r ν(r)^{1+c₀} π(r)^{−c₀} e^{γ_k S(r)}` one has
`R_{k+1} = Σ_r ν(r)^{1+c₀}π(r)^{−c₀}e^{γ_kS(r)} · stepPhi(A_r, k)` exactly, `R_0 = 1`, and
`E_ν(dν/dπ)^{c₀} ≤ R_K`.

Reused (CLOCK-DISCRETE): `ClockData.sum_recs_succ_eq`, `ClockData.recordProb_cons`,
`ClockData.blockLaw_cons`, `ClockData.blockLaw_ne_zero`, `ClockData.annSet_valid`,
`ClockData.length_of_mem_recs`, `ClockData.recordProb_nil`, `ClockData.recordProb_nonneg`,
`ClockData.transProb_nonneg`, `ClockData.restrictB_valid`, `ClockData.actK_zero`;
Mathlib `Real.mul_rpow`, `Real.one_rpow`, `Real.exp_add`, `Real.one_le_exp`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS.SCClkHard.N

open Finset SCClock

variable {V : Type} [DecidableEq V] {ι : Type}

/-- The weighted sums `R_k = Σ_r ν(r)^{1+c₀} π(r)^{−c₀} e^{γ_k S(A_r,k)}`. -/
def renyiW (M : ClockData V) (J : Finset ι) (Bs : ι → Finset V) (c₀ L : ℝ) (k : ℕ) : ℝ :=
  ∑ r ∈ M.recs k, if M.recordProb r = 0 then 0 else
    M.recordProb r ^ (1 + c₀) * M.blockLaw J Bs r ^ (-c₀) *
      Real.exp (gam M.ε L k * sDev M J Bs (annSet r) k)

theorem gam_nonneg {M : ClockData V} (hM : M.Valid) (L : ℝ) (k : ℕ) : 0 ≤ gam M.ε L k :=
  Real.rpow_nonneg (pow_nonneg (sub_nonneg.2 hM.eps_le_one) k) L

theorem sDev_nonneg (M : ClockData V) (J : Finset ι) (Bs : ι → Finset V) (A : Finset V) (k : ℕ) :
    0 ≤ sDev M J Bs A k :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem blockLaw_nonneg {M : ClockData V} (hM : M.Valid) (J : Finset ι) (Bs : ι → Finset V)
    (r : List (Finset V)) : 0 ≤ M.blockLaw J Bs r :=
  Finset.prod_nonneg fun i _ =>
    ClockData.recordProb_nonneg (ClockData.restrictB_valid hM (Bs i)) _

theorem blockKernel_nonneg {M : ClockData V} (hM : M.Valid) (J : Finset ι) (Bs : ι → Finset V)
    (A : Finset V) (k : ℕ) (N : Finset V) : 0 ≤ M.blockKernel J Bs A k N :=
  Finset.prod_nonneg fun i _ =>
    ClockData.transProb_nonneg (ClockData.restrictB_valid hM (Bs i)) _ _ _

theorem stepPhi_nonneg {M : ClockData V} (hM : M.Valid) (J : Finset ι) (Bs : ι → Finset V)
    (c₀ L : ℝ) (A : Finset V) (k : ℕ) : 0 ≤ stepPhi M J Bs c₀ L A k := by
  unfold stepPhi
  refine Finset.sum_nonneg fun N _ => ?_
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (ClockData.transProb_nonneg hM _ _ _) _)
      (Real.rpow_nonneg (blockKernel_nonneg hM J Bs _ _ _) _)) (Real.exp_pos _).le

/-- At the start both posteriors are the prior: `m̄ = m` at `(∅, 0)`. -/
theorem postE_restrictB_zero (M : ClockData V) (B' : Finset V) (f : Finset V → ℝ) :
    (M.restrictB B').postE ∅ 0 f = M.postE ∅ 0 f := by
  unfold ClockData.postE ClockData.postLaw
  rw [ClockData.actK_zero, ClockData.actK_zero]
  rfl

theorem sDev_empty_zero (M : ClockData V) (J : Finset ι) (Bs : ι → Finset V) :
    sDev M J Bs ∅ 0 = 0 := by
  unfold sDev
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun ρ _ => ?_
  unfold devP patM patMb
  rw [Finset.empty_inter, postE_restrictB_zero]
  ring

theorem renyiW_zero {M : ClockData V} (hM : M.Valid) (J : Finset ι) (Bs : ι → Finset V)
    (c₀ L : ℝ) : renyiW M J Bs c₀ L 0 = 1 := by
  unfold renyiW
  simp only [ClockData.recs, Finset.sum_singleton]
  have h1 : M.recordProb [] = 1 := ClockData.recordProb_nil hM
  have h2 : M.blockLaw J Bs [] = 1 := by
    unfold ClockData.blockLaw
    exact Finset.prod_eq_one fun i _ =>
      ClockData.recordProb_nil (ClockData.restrictB_valid hM (Bs i))
  have h3 : gam M.ε L 0 = 1 := by unfold gam; simp
  have h4 : sDev M J Bs (annSet ([] : List (Finset V))) 0 = 0 := sDev_empty_zero M J Bs
  rw [if_neg (by rw [h1]; norm_num), h1, h2, h3, h4]
  simp

theorem renyiSum_le_renyiW {M : ClockData V} (hM : M.Valid) (J : Finset ι) (Bs : ι → Finset V)
    (c₀ L : ℝ) (K : ℕ) : renyiSum M J Bs c₀ K ≤ renyiW M J Bs c₀ L K := by
  unfold renyiSum renyiW
  refine Finset.sum_le_sum fun r _ => ?_
  split_ifs
  · exact le_rfl
  · have h0 : 0 ≤ M.recordProb r ^ (1 + c₀) * M.blockLaw J Bs r ^ (-c₀) :=
      mul_nonneg (Real.rpow_nonneg (ClockData.recordProb_nonneg hM r) _)
        (Real.rpow_nonneg (blockLaw_nonneg hM J Bs r) _)
    have h1 : 1 ≤ Real.exp (gam M.ε L K * sDev M J Bs (annSet r) K) :=
      Real.one_le_exp (mul_nonneg (gam_nonneg hM L K) (sDev_nonneg M J Bs _ K))
    calc M.recordProb r ^ (1 + c₀) * M.blockLaw J Bs r ^ (-c₀)
        = M.recordProb r ^ (1 + c₀) * M.blockLaw J Bs r ^ (-c₀) * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 h0

theorem renyiW_nonneg {M : ClockData V} (hM : M.Valid) (J : Finset ι) (Bs : ι → Finset V)
    (c₀ L : ℝ) (k : ℕ) : 0 ≤ renyiW M J Bs c₀ L k := by
  unfold renyiW
  refine Finset.sum_nonneg fun r _ => ?_
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (ClockData.recordProb_nonneg hM r) _)
      (Real.rpow_nonneg (blockLaw_nonneg hM J Bs r) _)) (Real.exp_pos _).le

/-- **One step**: `R_{k+1} ≤ ρ R_k` when every one-step factor at step `k` is at most `ρ`
(exact identity `R_{k+1} = Σ_r T_k(r) · stepPhi(A_r, k)`). -/
theorem renyiW_succ_le {M : ClockData V} (hM : M.Valid) (J : Finset ι) (Bs : ι → Finset V)
    (c₀ L ρ : ℝ) (k : ℕ)
    (hρ : ∀ A ∈ indepSets M.G M.S, A ⊆ M.B → stepPhi M J Bs c₀ L A k ≤ ρ) :
    renyiW M J Bs c₀ L (k + 1) ≤ ρ * renyiW M J Bs c₀ L k := by
  unfold renyiW
  rw [ClockData.sum_recs_succ_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun r hr => ?_
  have hlen : r.length = k := ClockData.length_of_mem_recs hr
  by_cases h0 : M.recordProb r = 0
  · rw [if_pos h0, mul_zero]
    refine le_of_eq (Finset.sum_eq_zero fun N _ => ?_)
    rw [if_pos (by rw [ClockData.recordProb_cons hM, h0, zero_mul])]
  · rw [if_neg h0]
    have hA := ClockData.annSet_valid hM h0
    have hstep := hρ (annSet r) hA.1 hA.2
    set T := M.recordProb r ^ (1 + c₀) * M.blockLaw J Bs r ^ (-c₀) *
      Real.exp (gam M.ε L k * sDev M J Bs (annSet r) k) with hT
    have hT0 : 0 ≤ T := mul_nonneg (mul_nonneg
      (Real.rpow_nonneg (ClockData.recordProb_nonneg hM r) _)
      (Real.rpow_nonneg (blockLaw_nonneg hM J Bs r) _)) (Real.exp_pos _).le
    have hid : ∑ N ∈ M.B.powerset, (if M.recordProb (N :: r) = 0 then 0 else
        M.recordProb (N :: r) ^ (1 + c₀) * M.blockLaw J Bs (N :: r) ^ (-c₀) *
          Real.exp (gam M.ε L (k + 1) * sDev M J Bs (annSet (N :: r)) (k + 1))) =
        T * stepPhi M J Bs c₀ L (annSet r) k := by
      unfold stepPhi
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun N _ => ?_
      rw [ClockData.recordProb_cons hM, ClockData.blockLaw_cons hM, hlen]
      by_cases hw : M.transProb (annSet r) k N = 0
      · rw [if_pos (by rw [hw, mul_zero]), if_pos hw, mul_zero]
      · rw [if_neg (mul_ne_zero h0 hw), if_neg hw]
        have hν0 := ClockData.recordProb_nonneg hM r
        have hw0 := ClockData.transProb_nonneg hM (annSet r) k N
        have hπ0 := blockLaw_nonneg hM J Bs r
        have hwb0 := blockKernel_nonneg hM J Bs (annSet r) k N
        rw [Real.mul_rpow hν0 hw0, Real.mul_rpow hπ0 hwb0]
        have hann : annSet (N :: r) = annSet r ∪ N := rfl
        rw [hann, hT]
        have hexp : Real.exp (gam M.ε L (k + 1) * sDev M J Bs (annSet r ∪ N) (k + 1)) =
            Real.exp (gam M.ε L k * sDev M J Bs (annSet r) k) *
              Real.exp (gam M.ε L (k + 1) * sDev M J Bs (annSet r ∪ N) (k + 1) -
                gam M.ε L k * sDev M J Bs (annSet r) k) := by
          rw [← Real.exp_add]; ring_nf
        rw [hexp]
        ring
    rw [hid]
    calc T * stepPhi M J Bs c₀ L (annSet r) k ≤ T * ρ := mul_le_mul_of_nonneg_left hstep hT0
      _ = ρ * T := mul_comm _ _

/-- **c37_iter** (frozen `C37IterStmt`). -/
theorem c37_iter : C37IterStmt := by
  intro V _ M ι J Bs c₀ L ρ K hM _ hstep
  refine (renyiSum_le_renyiW hM J Bs c₀ L K).trans ?_
  have key : ∀ k ≤ K, renyiW M J Bs c₀ L k ≤ ρ ^ k := by
    intro k
    induction k with
    | zero => intro _; rw [renyiW_zero hM]; simp
    | succ k ih =>
      intro hk
      have hkK : k < K := hk
      have hρ0 : 0 ≤ ρ := le_trans (stepPhi_nonneg hM J Bs c₀ L ∅ 0)
        (hstep 0 (by omega) ∅ (SCClock.empty_mem_indepSets _) (Finset.empty_subset _))
      calc renyiW M J Bs c₀ L (k + 1) ≤ ρ * renyiW M J Bs c₀ L k :=
            renyiW_succ_le hM J Bs c₀ L ρ k (hstep k hkK)
        _ ≤ ρ * ρ ^ k := mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hk)) hρ0
        _ = ρ ^ (k + 1) := by ring
  exact key K le_rfl

end CritFPTAS.SCClkHard.N
