import CritFPTAS.CompT4Lemmas
import CritFPTAS.SCChainN_retain_basic

/-!
# COMP-T4: the `ChainR4R5Hyp` adapter (sorry-free)

Task T4 of `reports/COMPOSITION-PLAN.md` §3. Proves

`CompT4.chainR4R5Hyp_of_bundle : SCChain.ChainBundleStmt d Qd → SCV6.ChainR4R5Hyp d Qd`

(consumer `SCV6Defs.lean:521`, producer `SCChainDefs.lean:443`), with **no further hypothesis**.

Choices (COMPOSITION-PLAN §3 T4):
* label class `a := 1/2` and omitted-root basis label `ε₀ := 1/2` (`omitLab d (1/2) Y' S` satisfies
  `ChainLabels d (1/2) X Y'`);
* `L := L₀(1/2)`; `τs, C5, C6, C15, CR4, cZ, CZ, cA := τ, Ccore, C4, CS15, CR4, cZ, CZ, cA`;
  `CΦ' := max 0 CΦ`; `CA' := 2·CA`; `CN := max (2·Cb) CR0`; `rf0 := rb₀`;
* window data: for `R ≥ 1, η > 0`, `m := max m₀R5 (m₀R4 R η)`, `rm := rf₀ m`, `Cm := Cbm m`;
* per instance: `Φ t w ρ := Φ_t w`, `Z t w ρ := Zc_t w ρ` (by choice in `t`);
* per path: `par` from `SCForest.exists_bfsForest`, `Y' := retainRoots P w par m`, `A := Aext ρ`.

Imports: `CompT4Lemmas` (sorry-free, root + frozen Defs), and the proved SC-CHAIN node file
`SCChainN_retain_basic.lean` (imports only the frozen `SCChainDefs`; sorry-free).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace CompT4

open Finset AH

/-- **The `ChainR4R5Hyp` adapter** (COMPOSITION-PLAN T4; `SCV6Defs.lean:521` ⇐ `SCChainDefs.lean:443`). -/
theorem chainR4R5Hyp_of_bundle {d : ℕ} (hd : 2 ≤ d) {m : ℕ} (Qd : AH.Quadrature d m)
    (h : SCChain.ChainBundleStmt d Qd) : SCV6.ChainR4R5Hyp d Qd := by
  obtain ⟨L₀, hL⟩ := h (1 / 2) (by norm_num)
  obtain ⟨τ, Ccore, C4, κ, cZ, CZ, CΦ, cA, CA, CR4, CS15, Cb, CR0, rb₀, m₀R5, m₀R4, rf₀, Cbm,
    hτ, hCcore, hC4, hκ, hcZ, hcA, hCA, hCR4, hCS15, hCb, hCR0, hCbm, hV⟩ := hL L₀ le_rfl
  have hret := SCChain.N.retain_basic_proof hd
  refine ⟨1 / 2, L₀, cZ, CZ, max 0 CΦ, cA, 2 * CA, max (2 * Cb) CR0, CR4, τ, Ccore, C4, CS15, rb₀,
    by norm_num, le_rfl, hcZ, le_max_left _ _, hcA, by linarith,
    le_trans hCR0 (le_max_right _ _), hCR4, hτ, hCcore, hC4, hCS15, ?_⟩
  intro R hR η hη
  refine ⟨Cbm (max m₀R5 (m₀R4 R η)), rf₀ (max m₀R5 (m₀R4 R η)), hCbm _, ?_⟩
  intro V _ _ P Dp n hS hVn hD
  choose Φt Zt hΦ1 hΦ16 hZc hpath using fun t => hV V P Dp n hS hVn hD t
  refine ⟨fun t w _ => Φt t w, fun t w ρ => Zt t w ρ, ?_, ?_, ?_, ?_⟩
  · intro t w ρ
    exact ⟨hΦ1 t w, le_trans zero_le_one ((hZc t).1 w ρ)⟩
  · intro t
    have hbase : (1 : ℝ) ≤ 2 * (n : ℝ) + 2 := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le hbase (le_max_right 0 CΦ))
    unfold augLiveSum
    refine le_trans (sum_le_sum fun w _ => ?_) (hΦ16 t)
    split_ifs
    · rw [← sum_mul, postW_sum Qd hd w, one_mul]
    · exact mul_nonneg (by unfold mass; positivity)
        (pow_nonneg (le_trans zero_le_one (hΦ1 t w)) 16)
  · intro t
    unfold augLiveSum
    refine le_trans (sum_le_sum fun w _ => ?_) (hZc t).2
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (by unfold mass; positivity)
        (sum_nonneg fun ρ _ => mul_nonneg (postW_nonneg Qd w ρ) (Real.exp_pos _).le)
  · intro t _ht w ρ hw
    dsimp only
    have hbl : P.bareLiveP t w := P.sdl_bareLive_of_live w hw
    obtain ⟨par, hpar⟩ := SCForest.exists_bfsForest (SCForest.exH P (SCGreen.barePath P w))
      (SCForest.exX P (SCGreen.barePath P w))
    have hp := hpath t w hw par hpar (max m₀R5 (m₀R4 R η)) (le_max_left _ _)
    dsimp only at hp
    obtain ⟨hbS, hU⟩ := hp
    have hrb0 := hret V P w par (max m₀R5 (m₀R4 R η)) L₀ (1 / 2) (fun _ => 0)
    dsimp only at hrb0
    obtain ⟨hYsub, hYX, -, hFar, -⟩ := hrb0
    refine ⟨par, SCChain.retainRoots P w par (max m₀R5 (m₀R4 R η)), hpar, hYsub, hFar,
      (card_sdiff_le_bStar P w par _).trans (hbS _ le_rfl), ?_⟩
    intro S _hSsub
    have hCL := chainLabels_omitLab d (SCForest.exX P (SCGreen.barePath P w))
      (SCChain.retainRoots P w par (max m₀R5 (m₀R4 R η))) S
    have hrb := hret V P w par (max m₀R5 (m₀R4 R η)) L₀ (1 / 2)
      (SCV6.omitLab d (1 / 2) (SCChain.retainRoots P w par (max m₀R5 (m₀R4 R η))) S)
    dsimp only at hrb
    obtain ⟨-, -, -, -, hlab⟩ := hrb
    have hact := (hlab (by norm_num) hCL).2
    obtain ⟨B, Aext, hrest⟩ := hU _ hCL
    obtain ⟨hB1, hBA, hCore, hkS, hlag, hR4, hN, hJ, -, hR5, hrec, -, hS15a, hS15b⟩ := hrest
    have hA1 : ∀ ω, 1 ≤ Aext ρ ω := fun ω =>
      one_le_of_add (hB1 ω) (hBA ρ ω) (sum_nonneg fun _ _ => sq_nonneg _)
    have hbS2 := bStar_le_two_bStar P w par (max m₀R5 (m₀R4 R η))
    have hbv := le_trans zero_le_one
      (SCV6.bStar_pos P w (SCChain.retainRoots P w par (max m₀R5 (m₀R4 R η))))
    refine ⟨Aext ρ, hA1, fun ω => ?_, fun ω s hs0 hs1 => ?_, ?_⟩
    · exact per_omega_fields _ _ d par _ _ _ ω
        (SCSparse.lagD (SCGreen.barePath P w) (SCChain.ownerAsg P w)) (SCV6.ordOwnerNat P w)
        (SCInterp.dirD P Qd w ρ) (SCInterp.dirE P Qd w ρ) hYX hCcore hC4 (hB1 ω) (hBA ρ ω)
        (hCore ω) (hkS ω) (hlag ω) (fun i hi j hj => lagD_eq P w hbl (hYsub hi) (hYsub hj))
        (hS15a ρ ω) (hS15b ρ ω)
    · rw [binWin_eq_winChainExp P _ _ w _ hYsub, chainJ_eq_Jval P _ _ w _ hYsub]
      exact r4_field hR hη hCR4 (hJ ω) (hB1 ω) (sum_nonneg fun _ _ => sq_nonneg _) (hBA ρ ω)
        (hR4 R η hR hη (le_max_right _ _) s hs0 hs1 ω)
    · have hZ0 := z0_le (CA := CA) hCA (le_trans zero_le_one ((hZc t).1 w ρ))
        (biasCharge_nonneg P w) hbS2
      obtain ⟨h1, h2⟩ := r5_fields _ _ d _ _ (Aext ρ) _
        (SCV6.chainJ (SCForest.exH P (SCGreen.barePath P w))
          (SCForest.exX P (SCGreen.barePath P w)) d P w
          (SCV6.omitLab d (1 / 2) (SCChain.retainRoots P w par (max m₀R5 (m₀R4 R η))) S)
          (SCChain.retainRoots P w par (max m₀R5 (m₀R4 R η)))
          (SCArms.crowdSet (SCForest.exH P (SCGreen.barePath P w))
            (SCForest.exX P (SCGreen.barePath P w)) par L₀))
        hact hA1 hcA hJ (fun ω => chainJ_eq_Jval P _ _ w _ hYsub _ ω) hN (hR5 ρ) hZ0
      refine ⟨h1, h2, ?_⟩
      rw [chainN_eq_auxN P _ _ w _ hYsub]
      exact recip_field (hΦ1 t w) hCb hbS2 hbv (dampCharge_nonneg P hD _ t w) hrec

end CompT4
end CritFPTAS
