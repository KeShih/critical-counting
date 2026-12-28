import CritFPTAS.SCCutsULDefs
import CritFPTAS.sccutspreN_cut_markov
import CritFPTAS.snprobN_hcMu_prob

/-!
# CUTS-UL node `cut_condE_sep` (proved leaf node)

Proves `CutCondESepStmt d` (`proof/cuts.md:62,156`): spatial Markov separation for `occB x` on a
forward cut `T` with vacant excluded predecessor `a` (`lam a = 0`) and exterior conditioning set
`S` disjoint from the interior labels `T.S.image T.lab`.

Reuses `CritFPTAS.SCCutsPre.N.cut_markov_aux` (`VS`, `ov`, `R`, `fW`, `sum_split`, `ov_out`,
`ov_lab`, `weight_split`) and `CritFPTAS.SCProb.N.hcMu_prob`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCCutsUL.N

open CritFPTAS.SCCutsUL
open CritFPTAS.SCCutsPre.N.cut_markov_aux

/-- Fibre-sum factorization on any exterior conditioning set `B' ⊇ bdry d T` disjoint from `VS T`. -/
private lemma fib_sum_ext {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {x : V} {pre : Option V}
    {T : SCCutsPre.Cut V d} (hc : SCCutsPre.IsCut G d x pre T)
    (lam : V → ℝ) (hpre : ∀ b, pre = some b → lam b = 0) (σ : V → Bool)
    (B' : Finset V) (hB : SCCutsPre.bdry d T ⊆ B') (hB_out : ∀ z ∈ B', z ∉ VS T)
    (Y : (V → Bool) → ℝ) (h : Finset (List (Fin (d + 1))) → ℝ)
    (hY : ∀ J ⊆ T.S, ∀ ρ : V → Bool, Y (ov T J ρ) = h J) :
    ∑ τ, (if (∀ z ∈ B', τ z = σ z) then SCProb.hcWeight G lam τ * Y τ else 0) =
      (∑ J ∈ T.S.powerset, fW T lam σ J * h J) *
        ∑ ρ ∈ R T, (if (∀ z ∈ B', ρ z = σ z) then SCProb.hcWeight G lam ρ else 0) := by
  rw [sum_split T hc.inj, sum_mul]
  refine sum_congr rfl fun J hJ => ?_
  have hJ' : J ⊆ T.S := mem_powerset.1 hJ
  rw [mul_sum]
  refine sum_congr rfl fun ρ hρ => ?_
  have hρ' : ∀ z ∈ VS T, ρ z = false := (mem_filter.1 hρ).2
  have hfib : (∀ z ∈ B', ov T J ρ z = σ z) ↔ (∀ z ∈ B', ρ z = σ z) :=
    ⟨fun h z hz => by rw [← ov_out J ρ (hB_out z hz)]; exact h z hz,
      fun h z hz => by rw [ov_out J ρ (hB_out z hz)]; exact h z hz⟩
  by_cases hf : ∀ z ∈ B', ρ z = σ z
  · have hfB : ∀ z ∈ SCCutsPre.bdry d T, ρ z = σ z := fun z hz => hf z (hB hz)
    rw [if_pos (hfib.2 hf), if_pos hf, weight_split hc lam hpre σ hJ' hρ' hfB, hY J hJ' ρ]
    ring
  · rw [if_neg (fun h' => hf (hfib.1 h')), if_neg hf, mul_zero]

/-- On a support point `σ`, `condE` of `occB x` given `B' ⊇ bdry d T` disjoint from `VS T`
depends only on the boundary `bdry d T` through `fW`. -/
private lemma condE_occB_eq {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {x : V} {pre : Option V}
    {T : SCCutsPre.Cut V d} (hc : SCCutsPre.IsCut G d x pre T)
    (lam : V → ℝ) (hlam : ∀ v, 0 ≤ lam v) (hpre : ∀ b, pre = some b → lam b = 0)
    (σ : V → Bool) (hσ : 0 < SCProb.hcMu G lam σ)
    (B' : Finset V) (hB : SCCutsPre.bdry d T ⊆ B') (hB_out : ∀ z ∈ B', z ∉ VS T) :
    SCCutsPre.condE (SCProb.hcMu G lam) B' (SCCutsPre.occB x) σ =
      (∑ J ∈ T.S.powerset, fW T lam σ J * (if ([] : List (Fin (d + 1))) ∈ J then (1 : ℝ) else 0)) /
        (∑ J ∈ T.S.powerset, fW T lam σ J * 1) := by
  set W : (V → Bool) → ℝ := SCProb.hcWeight G lam
  set Zg : ℝ := ∑ τ, W τ
  set gB : ℝ := ∑ ρ ∈ R T, (if (∀ z ∈ B', ρ z = σ z) then W ρ else 0)
  set Fs : ℝ := ∑ J ∈ T.S.powerset, fW T lam σ J * 1
  set Ns : ℝ := ∑ J ∈ T.S.powerset,
    fW T lam σ J * (if ([] : List (Fin (d + 1))) ∈ J then (1 : ℝ) else 0)
  have hocc : ∀ J ⊆ T.S, ∀ ρ : V → Bool,
      SCCutsPre.occB x (ov T J ρ) = if ([] : List (Fin (d + 1))) ∈ J then (1 : ℝ) else 0 := by
    intro J hJ ρ
    rw [← hc.root_lab]
    unfold SCCutsPre.occB
    rw [ov_lab hc.inj hJ ρ hc.root_mem]
    by_cases h0 : ([] : List (Fin (d + 1))) ∈ J <;> simp [h0]
  have hD : ∑ τ, (if (∀ z ∈ B', τ z = σ z) then W τ * 1 else 0) = Fs * gB :=
    fib_sum_ext hc lam hpre σ B' hB hB_out (fun _ => 1) (fun _ => 1) (fun _ _ _ => rfl)
  have hN : ∑ τ, (if (∀ z ∈ B', τ z = σ z) then W τ * SCCutsPre.occB x τ else 0) = Ns * gB :=
    fib_sum_ext hc lam hpre σ B' hB hB_out (SCCutsPre.occB x) _ hocc
  have hden : ∑ τ, (if (∀ z ∈ B', τ z = σ z) then SCProb.hcMu G lam τ else 0) = Fs * gB / Zg := by
    rw [← hD, sum_div]
    refine sum_congr rfl fun τ _ => ?_
    change (if ∀ z ∈ B', τ z = σ z then W τ / Zg else 0) = _
    split_ifs <;> simp
  have hnum : ∑ τ, (if (∀ z ∈ B', τ z = σ z) then
      SCProb.hcMu G lam τ * SCCutsPre.occB x τ else 0) = Ns * gB / Zg := by
    rw [← hN, sum_div]
    refine sum_congr rfl fun τ _ => ?_
    change (if ∀ z ∈ B', τ z = σ z then W τ / Zg * SCCutsPre.occB x τ else 0) = _
    split_ifs <;> ring
  have hmu_nn : ∀ τ, 0 ≤ SCProb.hcMu G lam τ := (SCProb.N.hcMu_prob G lam hlam).1
  have hpos : 0 < ∑ τ, (if (∀ z ∈ B', τ z = σ z) then SCProb.hcMu G lam τ else 0) := by
    have hle : (if (∀ z ∈ B', σ z = σ z) then SCProb.hcMu G lam σ else 0) ≤
        ∑ τ, (if (∀ z ∈ B', τ z = σ z) then SCProb.hcMu G lam τ else 0) :=
      Finset.single_le_sum
        (f := fun τ => if (∀ z ∈ B', τ z = σ z) then SCProb.hcMu G lam τ else 0)
        (fun τ _ => by
          by_cases h : ∀ z ∈ B', τ z = σ z
          · rw [if_pos h]; exact hmu_nn τ
          · rw [if_neg h])
        (Finset.mem_univ σ)
    have hσ_eq : (if (∀ z ∈ B', σ z = σ z) then SCProb.hcMu G lam σ else 0) =
        SCProb.hcMu G lam σ := if_pos (fun _ _ => rfl)
    rw [hσ_eq] at hle
    exact lt_of_lt_of_le hσ hle
  rw [hden] at hpos
  have hZ : Zg ≠ 0 := by
    intro h; rw [h, div_zero] at hpos; exact lt_irrefl _ hpos
  have hFg : Fs * gB ≠ 0 := by
    intro h; rw [h, zero_div] at hpos; exact lt_irrefl _ hpos
  have hg : gB ≠ 0 := right_ne_zero_of_mul hFg
  unfold SCCutsPre.condE
  rw [hnum, hden, div_div_div_cancel_right₀ hZ, mul_div_mul_right _ _ hg]

set_option linter.unusedVariables false in
/-- Spatial Markov on a forward cut with vacant pivot (`proof/cuts.md:62,156`). -/
theorem cut_condE_sep_proof {d : ℕ} (hd : 2 ≤ d) : CutCondESepStmt d := by
  intro V _ _ G _ lam hlam S a x T hc ha hS σ hσ
  have hpre : ∀ b, (some a : Option V) = some b → lam b = 0 := by
    rintro b h; cases h; exact ha
  have hbdry_out : ∀ z ∈ SCCutsPre.bdry d T, z ∉ VS T := by
    intro z hz hVS
    obtain ⟨γ, hγ, rfl⟩ := mem_image.1 hz
    obtain ⟨γ', hγ', he⟩ := mem_image.1 hVS
    exact hc.bdry_out γ hγ γ' hγ' he.symm
  have hunion_out : ∀ z ∈ SCCutsPre.bdry d T ∪ S, z ∉ VS T := by
    intro z hz hVS
    rcases mem_union.1 hz with hzB | hzS
    · exact hbdry_out z hzB hVS
    · obtain ⟨γ, hγ, rfl⟩ := mem_image.1 hVS
      exact hS γ hγ hzS
  rw [condE_occB_eq hc lam hlam hpre σ hσ (SCCutsPre.bdry d T ∪ S) subset_union_left hunion_out,
    condE_occB_eq hc lam hlam hpre σ hσ (SCCutsPre.bdry d T) Subset.rfl hbdry_out]

end CritFPTAS.SCCutsUL.N
