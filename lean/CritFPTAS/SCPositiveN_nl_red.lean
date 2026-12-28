import CritFPTAS.SCPositiveBasic

/-!
# SC-POSITIVE node `[NL-RED]` (sorry-free)

Design report: `formalization/reports/SCPOSITIVE-design.md` §5. Proves `nl_red_proof : PosNLRedStmt d`.
Source (positive.md §5, last sentences): "For `h_x>1` set those coordinates to zero in `B`, at cost at
most `2Σ_{h_x>1}h_x` in the centered log moment."

Proof: (1) a configuration below a feasible one is feasible (`hcWeight_pos_of_le`, activities
`≥ 0`); (2) zeroing the large sites one at a time, each step a feasible flip, gives
`|B(σ) − B(σ with the large sites zeroed)| ≤ Σ_{h>1} h` on the support (`abs_sub_zeroOut_le`);
(3) the truncated function has flip bounds `h·1{h ≤ 1}` (a flip at a large site does not change it;
at a small site it is a flip of the truncated configuration, between two feasible configurations);
(4) `|B − B'| ≤ S` on the support costs `2S` in the centred log moment (`centLogMGF_le_of_close`).

Reused: `SCProb.hcWeight`, `SCProb.hcMu`, `SCProb.flipAt`, `SCProb.occSet`, `CritFPTAS.IsIndep`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCPositive

open Finset

section aux

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A configuration whose occupied set is contained in that of a feasible one is feasible. -/
lemma hcWeight_pos_of_le {lam : V → ℝ} (hlam : ∀ x, 0 ≤ lam x) {ρ ρ' : V → Bool}
    (hρ : 0 < SCProb.hcWeight G lam ρ) (hsub : ∀ x, ρ' x = true → ρ x = true) :
    0 < SCProb.hcWeight G lam ρ' := by
  unfold SCProb.hcWeight at hρ ⊢
  split_ifs at hρ with hI
  · have hocc : SCProb.occSet ρ' ⊆ SCProb.occSet ρ := by
      intro x hx
      simp only [SCProb.occSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hsub x hx
    have hI' : IsIndep G (SCProb.occSet ρ') := fun x hx y hy => hI x (hocc hx) y (hocc hy)
    rw [if_pos hI']
    refine Finset.prod_pos fun x hx => ?_
    rcases (hlam x).eq_or_lt with h0 | hp
    · exfalso
      have : ∏ z ∈ SCProb.occSet ρ, lam z = 0 := Finset.prod_eq_zero (hocc hx) h0.symm
      linarith
    · exact hp
  · exact absurd hρ (lt_irrefl 0)

/-- Zero the sites of `R`. -/
def zeroOut (R : Finset V) (σ : V → Bool) : V → Bool := fun x => σ x && decide (x ∉ R)

lemma zeroOut_le (R : Finset V) (σ : V → Bool) (x : V) (h : zeroOut R σ x = true) : σ x = true := by
  unfold zeroOut at h; simp only [Bool.and_eq_true] at h; exact h.1

/-- Zeroing the sites of `R` one at a time: `|B(σ) − B(σ|_{Rᶜ})| ≤ Σ_{x∈R} h_x` on the support. -/
lemma abs_sub_zeroOut_le {lam : V → ℝ} (hlam : ∀ x, 0 ≤ lam x) {B : (V → Bool) → ℝ}
    {h : V → ℝ} (hh : ∀ x, 0 ≤ h x) (hB : IsFlipBound G lam B h) {σ : V → Bool}
    (hσ : 0 < SCProb.hcWeight G lam σ) (R : Finset V) :
    |B σ - B (zeroOut R σ)| ≤ ∑ x ∈ R, h x := by
  induction R using Finset.induction_on with
  | empty =>
    have : zeroOut ∅ σ = σ := by funext x; simp [zeroOut]
    rw [this]; simp
  | insert a R ha ih =>
    rw [Finset.sum_insert ha]
    by_cases hσa : σ a = true
    · have hflip : zeroOut (insert a R) σ = SCProb.flipAt (zeroOut R σ) a := by
        funext x
        unfold zeroOut SCProb.flipAt
        by_cases hx : x = a
        · subst hx; simp [ha, hσa]
        · rw [Function.update_of_ne hx]; simp [hx]
      have hp1 : 0 < SCProb.hcWeight G lam (zeroOut R σ) :=
        hcWeight_pos_of_le G hlam hσ (zeroOut_le R σ)
      have hp2 : 0 < SCProb.hcWeight G lam (SCProb.flipAt (zeroOut R σ) a) := by
        rw [← hflip]; exact hcWeight_pos_of_le G hlam hσ (zeroOut_le _ σ)
      have hstep := hB (zeroOut R σ) a hp1 hp2
      rw [hflip]
      calc |B σ - B (SCProb.flipAt (zeroOut R σ) a)|
          ≤ |B σ - B (zeroOut R σ)| + |B (zeroOut R σ) - B (SCProb.flipAt (zeroOut R σ) a)| :=
            abs_sub_le _ _ _
        _ ≤ ∑ x ∈ R, h x + h a := add_le_add ih hstep
        _ = h a + ∑ x ∈ R, h x := by ring
    · have heq : zeroOut (insert a R) σ = zeroOut R σ := by
        funext x
        unfold zeroOut
        by_cases hx : x = a
        · subst hx; simp [hσa]
        · simp [hx]
      rw [heq]; linarith [hh a]

/-- `|B − B'| ≤ S` on the support costs at most `2S` in the centred log moment. -/
lemma centLogMGF_le_of_close (μ B B' : (V → Bool) → ℝ) (hμ : ∀ σ, 0 ≤ μ σ)
    (hμ1 : ∑ σ, μ σ = 1) {S : ℝ} (hclose : ∀ σ, 0 < μ σ → |B σ - B' σ| ≤ S) :
    centLogMGF μ B ≤ centLogMGF μ B' + 2 * S := by
  have hE : expect μ B' - S ≤ expect μ B := by
    unfold expect
    have : ∑ σ, μ σ * B' σ - S = ∑ σ, (μ σ * B' σ - μ σ * S) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hμ1, one_mul]
    rw [this]
    refine Finset.sum_le_sum fun σ _ => ?_
    rcases (hμ σ).eq_or_lt with h0 | hp
    · rw [← h0]; simp
    · have := (abs_le.1 (hclose σ hp)).1
      nlinarith
  have hpos : ∀ F : (V → Bool) → ℝ, 0 < ∑ σ, μ σ * Real.exp (F σ) := by
    intro F
    obtain ⟨σ, hσ⟩ : ∃ σ, 0 < μ σ := by
      by_contra hcon; push Not at hcon
      have : ∑ σ, μ σ = 0 := Finset.sum_eq_zero fun σ _ => le_antisymm (hcon σ) (hμ σ)
      linarith
    exact lt_of_lt_of_le (mul_pos hσ (Real.exp_pos _))
      (Finset.single_le_sum (fun σ _ => mul_nonneg (hμ σ) (Real.exp_pos _).le) (Finset.mem_univ σ))
  unfold centLogMGF
  have hle : ∑ σ, μ σ * Real.exp (B σ - expect μ B) ≤
      (∑ σ, μ σ * Real.exp (B' σ - expect μ B')) * Real.exp (2 * S) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun σ _ => ?_
    rcases (hμ σ).eq_or_lt with h0 | hp
    · rw [← h0]; simp
    · rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hμ σ)
      have := (abs_le.1 (hclose σ hp)).2
      linarith
  calc Real.log (∑ σ, μ σ * Real.exp (B σ - expect μ B))
      ≤ Real.log ((∑ σ, μ σ * Real.exp (B' σ - expect μ B')) * Real.exp (2 * S)) :=
        Real.log_le_log (hpos _) hle
    _ = Real.log (∑ σ, μ σ * Real.exp (B' σ - expect μ B')) + 2 * S := by
        rw [Real.log_mul (hpos _).ne' (Real.exp_pos _).ne', Real.log_exp]

end aux

/-- **[NL-RED]** (positive.md §5, quoted in the module docstring). -/
theorem nl_red_proof {d : ℕ} (hd : 2 ≤ d) : PosNLRedStmt d := by
  intro V _ _ G _ lam hlam B h hh hB
  set L := univ.filter (fun x : V => 1 < h x) with hL
  have htr : ∀ σ, truncB h B σ = B (zeroOut L σ) := by
    intro σ
    unfold truncB
    congr 1
    funext x
    unfold zeroOut
    rw [hL]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
  refine ⟨fun σ x h1 h2 => ?_, ?_⟩
  · -- flip bounds of the truncated function
    rw [htr, htr]
    unfold truncH
    by_cases hx : h x ≤ 1
    · rw [if_pos hx]
      have hxL : x ∉ L := by rw [hL]; simp [hx]
      have hflip : zeroOut L (SCProb.flipAt σ x) = SCProb.flipAt (zeroOut L σ) x := by
        funext y
        unfold zeroOut SCProb.flipAt
        by_cases hy : y = x
        · subst hy; simp [hxL]
        · rw [Function.update_of_ne hy, Function.update_of_ne hy]
      rw [hflip]
      have hp1 : 0 < SCProb.hcWeight G lam (zeroOut L σ) :=
        hcWeight_pos_of_le G hlam h1 (zeroOut_le L σ)
      have hp2 : 0 < SCProb.hcWeight G lam (SCProb.flipAt (zeroOut L σ) x) := by
        rw [← hflip]; exact hcWeight_pos_of_le G hlam h2 (zeroOut_le L _)
      exact hB _ x hp1 hp2
    · rw [if_neg hx]
      have hxL : x ∈ L := by rw [hL]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; linarith
      have heq : zeroOut L (SCProb.flipAt σ x) = zeroOut L σ := by
        funext y
        unfold zeroOut SCProb.flipAt
        by_cases hy : y = x
        · subst hy; simp [hxL]
        · rw [Function.update_of_ne hy]
      rw [heq]; simp
  · -- the cost in the centred log moment
    have hμ := SCProb.hcMu_prob G lam hlam
    refine centLogMGF_le_of_close _ B (truncB h B) hμ.1 hμ.2 (fun σ hσ => ?_)
    have hw : 0 < SCProb.hcWeight G lam σ := by
      unfold SCProb.hcMu at hσ
      have hZ : 0 ≤ ∑ τ, SCProb.hcWeight G lam τ := Finset.sum_nonneg fun τ _ => by
        unfold SCProb.hcWeight; split_ifs
        · exact Finset.prod_nonneg fun x _ => hlam x
        · exact le_rfl
      by_contra hn; push Not at hn
      have : SCProb.hcWeight G lam σ / ∑ τ, SCProb.hcWeight G lam τ ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hn hZ
      linarith
    rw [htr]
    have := abs_sub_zeroOut_le G hlam hh hB hw L
    linarith

end CritFPTAS.SCPositive
