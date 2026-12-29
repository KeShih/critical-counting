import CritFPTAS.SCCutsP2Defs
import CritFPTAS.SCCutsPreFinal

/-!
# CUTS-P2 node `condE_sep_fwd`: proof (`condE_sep_fwd_proof`, type `CondESepFwdStmt`)

Spatial Markov on a forward cut with vacant predecessor (`proof/cuts.md:17,22,280`), reusing the
weight factorization of root `SCCutsPre.N.cut_markov_aux`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace CritFPTAS.SCCutsP2.N

open CritFPTAS.SCCutsP2
open CritFPTAS.SCCutsPre.N.cut_markov_aux

/-- Spatial Markov on a forward cut with vacant predecessor (`proof/cuts.md:17,22,280`). -/
theorem condE_sep_fwd_proof {d : ℕ} (hd : 2 ≤ d) : CondESepFwdStmt d := by
  intro V _ _ G _ lam hlam S a x T hc hlam_a hS σ hσ
  have hpre : ∀ b, (some a : Option V) = some b → lam b = 0 := fun b hb => by
    cases hb; exact hlam_a
  have hμ0 : ∀ τ, 0 ≤ SCProb.hcMu G lam τ := (SCProb.hcMu_prob G lam hlam).1
  set B := SCCutsPre.bdry d T with hBdef
  set W : (V → Bool) → ℝ := SCProb.hcWeight G lam with hWdef
  set Zg : ℝ := ∑ τ, W τ with hZgdef
  have hmu : ∀ τ, SCProb.hcMu G lam τ = W τ / Zg := fun _ => rfl
  -- Exterior vertices in `B ∪ S` lie outside `VS T`
  have hBS_out : ∀ z ∈ B ∪ S, z ∉ VS T := by
    intro z hz hVS
    obtain ⟨γ', hγ', rfl⟩ := mem_image.1 hVS
    rcases mem_union.1 hz with hB | hSm
    · obtain ⟨γ, hγ, he⟩ := mem_image.1 hB
      exact hc.bdry_out γ hγ γ' hγ' he
    · exact hS γ' hγ' hSm
  have hfib_BS : ∀ (J : Finset (List (Fin (d + 1)))) (ρ : V → Bool),
      (∀ z ∈ B ∪ S, ov T J ρ z = σ z) ↔ (∀ z ∈ B ∪ S, ρ z = σ z) := fun J ρ => by
    constructor
    · intro h z hz
      rw [← ov_out J ρ (hBS_out z hz)]
      exact h z hz
    · intro h z hz
      rw [ov_out J ρ (hBS_out z hz)]
      exact h z hz
  -- Observable `occB x` as `rowObs T 0 1 0`
  have hobs_eq : SCCutsPre.occB x = SCCutsPre.rowObs T 0 1 0 := by
    funext τ
    simp [SCCutsPre.rowObs, hc.root_lab]
  have hobs_ov : ∀ J ⊆ T.S, ∀ ρ : V → Bool,
      SCCutsPre.occB x (ov T J ρ) = SCHeat.linObs (1 : ℝ) (0 : Fin (d + 1) → ℝ) J := by
    intro J hJ ρ
    rw [hobs_eq, rowObs_ov hc 0 1 0 (fun _ hk => absurd rfl hk) hJ ρ, zero_add]
  -- Fibre sum factorization on `B ∪ S`
  have hfib_sum_BS : ∀ (Y : (V → Bool) → ℝ) (h : Finset (List (Fin (d + 1))) → ℝ),
      (∀ J ⊆ T.S, ∀ ρ : V → Bool, Y (ov T J ρ) = h J) →
      ∑ τ, (if (∀ z ∈ B ∪ S, τ z = σ z) then W τ * Y τ else 0) =
        (∑ J ∈ T.S.powerset, fW T lam σ J * h J) *
          ∑ ρ ∈ R T, (if (∀ z ∈ B ∪ S, ρ z = σ z) then W ρ else 0) := by
    intro Y h hY
    rw [sum_split T hc.inj, sum_mul]
    refine sum_congr rfl fun J hJ => ?_
    have hJ' : J ⊆ T.S := mem_powerset.1 hJ
    rw [mul_sum]
    refine sum_congr rfl fun ρ hρ => ?_
    have hρ' : ∀ z ∈ VS T, ρ z = false := (mem_filter.1 hρ).2
    by_cases hf : ∀ z ∈ B ∪ S, ρ z = σ z
    · have hfB : ∀ z ∈ B, ρ z = σ z := fun z hz => hf z (mem_union_left _ hz)
      rw [if_pos ((hfib_BS J ρ).2 hf), if_pos hf]
      dsimp only [W]
      rw [weight_split hc lam hpre σ hJ' hρ' hfB, hY J hJ' ρ]
      ring
    · rw [if_neg (fun h' => hf ((hfib_BS J ρ).1 h')), if_neg hf, mul_zero]
  set Fs : ℝ := ∑ J ∈ T.S.powerset, fW T lam σ J * 1 with hFsdef
  set Ns : ℝ := ∑ J ∈ T.S.powerset,
      fW T lam σ J * SCHeat.linObs (1 : ℝ) (0 : Fin (d + 1) → ℝ) J with hNsdef
  set gBS : ℝ := ∑ ρ ∈ R T, (if (∀ z ∈ B ∪ S, ρ z = σ z) then W ρ else 0) with hgBSdef
  set gB : ℝ := ∑ ρ ∈ R T, (if (∀ z ∈ B, ρ z = σ z) then W ρ else 0) with hgBdef
  -- Denominators and numerators on `B ∪ S` and on `B`
  have hden_BS : ∑ τ, (if (∀ z ∈ B ∪ S, τ z = σ z) then SCProb.hcMu G lam τ else 0) =
      Fs * gBS / Zg := by
    have hD := hfib_sum_BS (fun _ => 1) (fun _ => 1) (fun _ _ _ => rfl)
    rw [← hD, sum_div]
    refine sum_congr rfl fun τ _ => ?_
    rw [hmu]; split_ifs <;> simp
  have hnum_BS : ∑ τ, (if (∀ z ∈ B ∪ S, τ z = σ z) then
      SCProb.hcMu G lam τ * SCCutsPre.occB x τ else 0) = Ns * gBS / Zg := by
    have hN := hfib_sum_BS (SCCutsPre.occB x)
      (SCHeat.linObs (1 : ℝ) (0 : Fin (d + 1) → ℝ)) hobs_ov
    rw [← hN, sum_div]
    refine sum_congr rfl fun τ _ => ?_
    rw [hmu]; split_ifs <;> ring
  have hden_B : ∑ τ, (if (∀ z ∈ B, τ z = σ z) then SCProb.hcMu G lam τ else 0) =
      Fs * gB / Zg := by
    have hD := fib_sum hc lam hpre σ (fun _ => 1) (fun _ => 1) (fun _ _ _ => rfl)
    rw [← hD, sum_div]
    refine sum_congr rfl fun τ _ => ?_
    rw [hmu, hWdef]; split_ifs <;> simp
  have hnum_B : ∑ τ, (if (∀ z ∈ B, τ z = σ z) then
      SCProb.hcMu G lam τ * SCCutsPre.occB x τ else 0) = Ns * gB / Zg := by
    have hN := fib_sum hc lam hpre σ (SCCutsPre.occB x)
      (SCHeat.linObs (1 : ℝ) (0 : Fin (d + 1) → ℝ)) hobs_ov
    rw [← hN, sum_div]
    refine sum_congr rfl fun τ _ => ?_
    rw [hmu, hWdef]; split_ifs <;> ring
  -- Positivity of both denominators (witnessed by `σ` itself)
  have hpos_BS : 0 < Fs * gBS / Zg := by
    rw [← hden_BS]
    have hle : (if (∀ z ∈ B ∪ S, σ z = σ z) then SCProb.hcMu G lam σ else 0) ≤
        ∑ τ, (if (∀ z ∈ B ∪ S, τ z = σ z) then SCProb.hcMu G lam τ else 0) :=
      Finset.single_le_sum
        (f := fun τ => if (∀ z ∈ B ∪ S, τ z = σ z) then SCProb.hcMu G lam τ else 0)
        (fun τ _ => by
          split_ifs
          · exact hμ0 τ
          · exact le_rfl) (mem_univ σ)
    rw [if_pos (fun _ _ => rfl)] at hle
    exact lt_of_lt_of_le hσ hle
  have hpos_B : 0 < Fs * gB / Zg := by
    rw [← hden_B]
    have hle : (if (∀ z ∈ B, σ z = σ z) then SCProb.hcMu G lam σ else 0) ≤
        ∑ τ, (if (∀ z ∈ B, τ z = σ z) then SCProb.hcMu G lam τ else 0) :=
      Finset.single_le_sum
        (f := fun τ => if (∀ z ∈ B, τ z = σ z) then SCProb.hcMu G lam τ else 0)
        (fun τ _ => by
          split_ifs
          · exact hμ0 τ
          · exact le_rfl) (mem_univ σ)
    rw [if_pos (fun _ _ => rfl)] at hle
    exact lt_of_lt_of_le hσ hle
  have hZne : Zg ≠ 0 := by intro h; rw [h, div_zero] at hpos_B; exact lt_irrefl 0 hpos_B
  have hBSne : Fs * gBS ≠ 0 := by intro h; rw [h, zero_div] at hpos_BS; exact lt_irrefl 0 hpos_BS
  have hBne : Fs * gB ≠ 0 := by intro h; rw [h, zero_div] at hpos_B; exact lt_irrefl 0 hpos_B
  have hgBSne : gBS ≠ 0 := right_ne_zero_of_mul hBSne
  have hgBne : gB ≠ 0 := right_ne_zero_of_mul hBne
  unfold SCCutsPre.condE
  rw [hnum_BS, hden_BS, hnum_B, hden_B,
    div_div_div_cancel_right₀ hZne, div_div_div_cancel_right₀ hZne,
    mul_div_mul_right _ _ hgBSne, mul_div_mul_right _ _ hgBne]

end CritFPTAS.SCCutsP2.N
