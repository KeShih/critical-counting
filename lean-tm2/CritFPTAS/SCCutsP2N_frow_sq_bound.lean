import CritFPTAS.SCCutsP2Defs
import CritFPTAS.SCCutsPreFinal

/-!
# CUTS-P2 node `frow_sq_bound`: proof (`frow_sq_bound_proof`, type `FrowSqBoundStmt`)

Pointwise full-cut comparison `F_i² ≤ (1 + λ_c)² M_i² + C d² V_i` covering both interior and
depth-1 boundary predecessors (`proof/cuts.md:22`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace CritFPTAS.SCCutsP2.N

open CritFPTAS.SCCutsP2

section helpers

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma occB_bounds (z : V) (σ : V → Bool) :
    0 ≤ SCCutsPre.occB z σ ∧ SCCutsPre.occB z σ ≤ 1 := by
  unfold SCCutsPre.occB; split_ifs <;> norm_num

private lemma condE_occB_bounds {μ : (V → Bool) → ℝ} (hμ : ∀ τ, 0 ≤ μ τ) (B : Finset V)
    (x : V) (σ : V → Bool) :
    0 ≤ SCCutsPre.condE μ B (SCCutsPre.occB x) σ ∧
      SCCutsPre.condE μ B (SCCutsPre.occB x) σ ≤ 1 := by
  unfold SCCutsPre.condE
  set num := ∑ τ, if (∀ z ∈ B, τ z = σ z) then μ τ * SCCutsPre.occB x τ else 0
  set den := ∑ τ, if (∀ z ∈ B, τ z = σ z) then μ τ else 0
  have hnum0 : 0 ≤ num := Finset.sum_nonneg fun τ _ => by
    split_ifs
    · exact mul_nonneg (hμ τ) (occB_bounds x τ).1
    · exact le_rfl
  have hden0 : 0 ≤ den := Finset.sum_nonneg fun τ _ => by
    split_ifs
    · exact hμ τ
    · exact le_rfl
  have hle : num ≤ den := Finset.sum_le_sum fun τ _ => by
    split_ifs
    · exact mul_le_of_le_one_right (hμ τ) (occB_bounds x τ).2
    · exact le_rfl
  refine ⟨div_nonneg hnum0 hden0, ?_⟩
  rcases hden0.eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]; norm_num
  · exact (div_le_one hpos).2 hle

private lemma sRow_bounds {d : ℕ} (hd : 2 ≤ d) {a x : V} (hax : G.Adj a x) :
    0 ≤ SCCutsPre.sRow (SCCutsPre.muC G d) a x ∧
      SCCutsPre.sRow (SCCutsPre.muC G d) a x ≤ 1 := by
  have hprob := SCProb.hcMu_prob G (fun _ => lamc d) (fun _ => (lamc_pos hd).le)
  have hμ0 : ∀ τ, 0 ≤ SCCutsPre.muC G d τ := hprob.1
  have hμ1 : ∑ τ, SCCutsPre.muC G d τ = 1 := hprob.2
  have hEx0 : 0 ≤ SCCutsPre.Ex (SCCutsPre.muC G d) (SCCutsPre.occB x) :=
    Finset.sum_nonneg fun τ _ => mul_nonneg (hμ0 τ) (occB_bounds x τ).1
  have h1m : 1 - SCCutsPre.Ex (SCCutsPre.muC G d) (SCCutsPre.occB a) =
      ∑ τ, SCCutsPre.muC G d τ * (1 - SCCutsPre.occB a τ) := by
    unfold SCCutsPre.Ex
    have : ∑ τ, SCCutsPre.muC G d τ * (1 - SCCutsPre.occB a τ) =
        (∑ τ, SCCutsPre.muC G d τ) - ∑ τ, SCCutsPre.muC G d τ * SCCutsPre.occB a τ := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun τ _ => by ring
    rw [this, hμ1]
  have hZpos : 0 < ∑ τ, SCProb.hcWeight G (fun _ => lamc d) τ := by
    have h0 : ∀ τ, 0 ≤ SCProb.hcWeight G (fun _ => lamc d) τ := fun τ => by
      unfold SCProb.hcWeight; split_ifs
      · exact Finset.prod_nonneg fun _ _ => (lamc_pos hd).le
      · exact le_rfl
    have hwf : SCProb.hcWeight G (fun _ => lamc d) (fun _ => false) = 1 := by
      unfold SCProb.hcWeight
      have hocc : SCProb.occSet (fun _ : V => false) = ∅ := by ext z; simp [SCProb.occSet]
      rw [hocc, if_pos (by intro u hu; exact (notMem_empty u hu).elim), Finset.prod_empty]
    have hle := Finset.single_le_sum (fun τ _ => h0 τ) (mem_univ (fun _ : V => false))
    linarith
  have hμf_pos : 0 < SCCutsPre.muC G d (fun _ => false) := by
    unfold SCCutsPre.muC SCProb.hcMu
    have hwf : SCProb.hcWeight G (fun _ => lamc d) (fun _ => false) = 1 := by
      unfold SCProb.hcWeight
      have hocc : SCProb.occSet (fun _ : V => false) = ∅ := by ext z; simp [SCProb.occSet]
      rw [hocc, if_pos (by intro u hu; exact (notMem_empty u hu).elim), Finset.prod_empty]
    rw [hwf]; exact div_pos one_pos hZpos
  have hden_pos : 0 < 1 - SCCutsPre.Ex (SCCutsPre.muC G d) (SCCutsPre.occB a) := by
    rw [h1m]
    have hterm : SCCutsPre.muC G d (fun _ => false) * (1 - SCCutsPre.occB a (fun _ => false)) ≤
        ∑ τ, SCCutsPre.muC G d τ * (1 - SCCutsPre.occB a τ) :=
      Finset.single_le_sum (f := fun τ => SCCutsPre.muC G d τ * (1 - SCCutsPre.occB a τ))
        (fun τ _ => mul_nonneg (hμ0 τ) (by linarith [(occB_bounds a τ).2]))
        (mem_univ (fun _ : V => false))
    have hval : SCCutsPre.occB a (fun _ => false) = 0 := by simp [SCCutsPre.occB]
    rw [hval, sub_zero, mul_one] at hterm
    linarith
  have hle : SCCutsPre.Ex (SCCutsPre.muC G d) (SCCutsPre.occB x) ≤
      1 - SCCutsPre.Ex (SCCutsPre.muC G d) (SCCutsPre.occB a) := by
    rw [h1m]
    unfold SCCutsPre.Ex
    refine Finset.sum_le_sum fun τ _ => ?_
    rcases (hμ0 τ).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · refine mul_le_mul_of_nonneg_left ?_ hpos.le
      have hind : IsIndep G (SCProb.occSet τ) := by
        by_contra hni
        unfold SCCutsPre.muC SCProb.hcMu SCProb.hcWeight at hpos
        rw [if_neg hni, zero_div] at hpos
        exact lt_irrefl 0 hpos
      cases hta : τ a
      · simp [SCCutsPre.occB, hta]; exact (occB_bounds x τ).2
      · have htx : τ x = false := by
          by_contra htx1
          have htx' : τ x = true := by simpa using htx1
          exact hind a (by simp [SCProb.occSet, hta]) x (by simp [SCProb.occSet, htx']) hax
        simp [SCCutsPre.occB, hta, htx]
  unfold SCCutsPre.sRow
  exact ⟨div_nonneg hEx0 hden_pos.le, (div_le_one hden_pos).2 hle⟩

private lemma abs_Frow_le_one {d : ℕ} (hd : 2 ≤ d) {a x : V} (hax : G.Adj a x)
    (T : SCCutsPre.Cut V d) (σ : V → Bool) :
    |SCCutsPre.Frow (SCCutsPre.muC G d) a x T σ| ≤ 1 := by
  have hprob := SCProb.hcMu_prob G (fun _ => lamc d) (fun _ => (lamc_pos hd).le)
  have hs := sRow_bounds G hd hax
  have hc := condE_occB_bounds (μ := SCCutsPre.muC G d) hprob.1 (insert a (SCCutsPre.bdry d T)) x
    (Function.update σ a false)
  unfold SCCutsPre.Frow
  rw [abs_le]
  constructor <;> linarith

end helpers

/-- Full-cut pointwise bound `F_i² ≤ (1+λ_c)² M_i² + C d² V_i` (`proof/cuts.md:22`). -/
theorem frow_sq_bound_proof {d : ℕ} (hd : 2 ≤ d) (hsep : MrowSepFrowStmt d) :
    FrowSqBoundStmt d := by
  intro V _ _ G _ a x K C Vi T hax hVi hadm σ hσ
  by_cases haB : a ∈ SCCutsPre.bdry d T
  · -- Predecessor `a` lies on the boundary: depth-1 leaf gives `1 ≤ C d² Vi`
    have hxa : G.Adj (T.lab []) a := by rw [hadm.cut.root_lab]; exact hax.symm
    obtain ⟨ka, hka_mem, hka_lab⟩ :
        ∃ i : Fin (d + 1), [i] ∈ T.S ∪ T.P ∧ T.lab [i] = a := by
      rcases hadm.cut.complete [] hadm.cut.root_mem a hxa with ⟨hne, -⟩ | ⟨-, hpre⟩ | ⟨i, hi, hl⟩
      · exact absurd rfl hne
      · cases hpre
      · exact ⟨i, by simpa using hi, by simpa using hl⟩
    have hkaP : [ka] ∈ T.P := by
      rcases mem_union.1 hka_mem with hS | hP
      · exfalso
        obtain ⟨γ, hγP, hγlab⟩ := mem_image.1 haB
        exact hadm.cut.bdry_out γ hγP [ka] hS (by rw [hγlab, hka_lab])
      · exact hP
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hterm : ((d : ℝ)⁻¹) ^ 2 ≤ SCCutsPre.leafMass d none T := by
      unfold SCCutsPre.leafMass
      have h1 : ((d : ℝ)⁻¹) ^ (2 * ([ka] : List (Fin (d + 1))).length) ≤
          ∑ γ ∈ T.P, ((d : ℝ)⁻¹) ^ (2 * γ.length) :=
        Finset.single_le_sum (f := fun γ : List (Fin (d + 1)) => ((d : ℝ)⁻¹) ^ (2 * γ.length))
          (fun _ _ => by positivity) hkaP
      have h2 : 0 ≤ ∑ γ ∈ T.S,
          (SCCutsPre.missing d none T γ : ℝ) * ((d : ℝ)⁻¹) ^ (2 * (γ.length + 1)) :=
        Finset.sum_nonneg fun _ _ => by positivity
      simp only [List.length_singleton, mul_one] at h1
      linarith
    have hmass : ((d : ℝ)⁻¹) ^ 2 ≤ (C : ℝ) * Vi := hterm.trans hadm.mass
    have h1_le : (1 : ℝ) ≤ (C : ℝ) * (d : ℝ) ^ 2 * Vi := by
      have hmul := mul_le_mul_of_nonneg_right hmass (sq_nonneg (d : ℝ))
      have hinv : ((d : ℝ)⁻¹) ^ 2 * (d : ℝ) ^ 2 = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hd_pos.ne', one_pow]
      linarith
    have hF1 : SCCutsPre.Frow (SCCutsPre.muC G d) a x T σ ^ 2 ≤ 1 := by
      have habs := abs_Frow_le_one G hd hax T σ
      nlinarith [sq_abs (SCCutsPre.Frow (SCCutsPre.muC G d) a x T σ), abs_nonneg (SCCutsPre.Frow (SCCutsPre.muC G d) a x T σ)]
    have hM0 : 0 ≤ (1 + lamc d) ^ 2 * SCCutsPre.Mrow (SCCutsPre.muC G d) a x T σ ^ 2 := by
      positivity
    linarith
  · -- Predecessor `a` is interior: apply separation identity
    have hF_abs := (hsep V G a x T hax haB σ hσ).2.2
    have h1lam : 0 ≤ 1 + lamc d := by linarith [lamc_pos hd]
    have hsq : SCCutsPre.Frow (SCCutsPre.muC G d) a x T σ ^ 2 ≤
        (1 + lamc d) ^ 2 * SCCutsPre.Mrow (SCCutsPre.muC G d) a x T σ ^ 2 := by
      have h := mul_self_le_mul_self (abs_nonneg _) hF_abs
      have h1 : |SCCutsPre.Frow (SCCutsPre.muC G d) a x T σ| ^ 2 =
          SCCutsPre.Frow (SCCutsPre.muC G d) a x T σ ^ 2 := sq_abs _
      have h2 : |SCCutsPre.Mrow (SCCutsPre.muC G d) a x T σ| ^ 2 =
          SCCutsPre.Mrow (SCCutsPre.muC G d) a x T σ ^ 2 := sq_abs _
      nlinarith
    have hrem : 0 ≤ (C : ℝ) * (d : ℝ) ^ 2 * Vi := by positivity
    linarith

end CritFPTAS.SCCutsP2.N
