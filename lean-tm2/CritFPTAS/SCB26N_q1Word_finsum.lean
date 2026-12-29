import CritFPTAS.SCB26Defs

/-!
# SC-B26 node proof: `q1Word_finsum`

Proves `SCB26.N.q1Word_finsum` (`SCB26Nodes.lean:26`, `transport.md:3`, `static.md:9`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCB26.N

open Finset Real
open CritFPTAS.SCB26
open CritFPTAS.Probe2A5 (Q1Word IsPathCostAt zWord)

/-- Node proof for `q1Word_finsum` (`transport.md:3`, `static.md:9`). -/
theorem q1Word_finsum_proof {d : ℕ} (hd : 2 ≤ d) : Q1WordFinSumStmt d := by
  have hpart1 : ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (t : ℕ)
      (ι : Type) (s : Finset ι), s.Nonempty →
      ∀ (Zw : ι → Word d t → ℝ) (c N : ι → ℝ) (c₀ : ℝ),
        (∀ k ∈ s, ∀ w, (P.bareRun w).isSome → 0 ≤ Zw k w) →
        0 ≤ c₀ → (∀ k ∈ s, (s.card : ℝ) * c₀ ≤ c k) →
        (∀ k ∈ s, Q1Word P t (Zw k) (c k) (N k)) →
        Q1Word P t (fun w => ∑ k ∈ s, Zw k w) c₀ ((∑ k ∈ s, N k) / s.card) := by
    intro V _ _ P t ι s hs Zw c N c₀ hZ0 hc₀ hck hk
    have hK : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
    have hpt : ∀ w : Word d t, (P.bareRun w).isSome →
        Real.exp (c₀ * ∑ k ∈ s, Zw k w) ≤
          ∑ k ∈ s, (s.card : ℝ)⁻¹ * Real.exp (c k * Zw k w) := by
      intro w hw
      have hJ := convexOn_exp.map_sum_le (t := s) (w := fun _ => (s.card : ℝ)⁻¹)
        (p := fun k => (s.card : ℝ) * c₀ * Zw k w) (fun _ _ => by positivity)
        (by rw [sum_const, nsmul_eq_mul]; field_simp) (fun _ _ => Set.mem_univ _)
      simp only [smul_eq_mul] at hJ
      have e : ∑ k ∈ s, (s.card : ℝ)⁻¹ * ((s.card : ℝ) * c₀ * Zw k w) = c₀ * ∑ k ∈ s, Zw k w := by
        rw [mul_sum]; exact sum_congr rfl fun k _ => by field_simp
      rw [e] at hJ
      refine hJ.trans (sum_le_sum fun k hk' => mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (hck k hk') (hZ0 k hk' w hw))
    unfold Q1Word at hk ⊢
    calc ∑ w : Word d t, (if (P.bareRun w).isSome then
            mass d t * Real.exp (c₀ * ∑ k ∈ s, Zw k w) else 0)
        ≤ ∑ w : Word d t, (if (P.bareRun w).isSome then
            mass d t * ∑ k ∈ s, (s.card : ℝ)⁻¹ * Real.exp (c k * Zw k w) else 0) := by
          refine sum_le_sum fun w _ => ?_
          split_ifs with hw
          · exact mul_le_mul_of_nonneg_left (hpt w hw) (Probe2A5.mass_nonneg d t)
          · exact le_rfl
      _ = (s.card : ℝ)⁻¹ * ∑ k ∈ s, ∑ w : Word d t,
            (if (P.bareRun w).isSome then mass d t * Real.exp (c k * Zw k w) else 0) := by
          rw [mul_sum]
          have hrhs : ∑ i ∈ s, (s.card : ℝ)⁻¹ * ∑ w : Word d t,
              (if (P.bareRun w).isSome then mass d t * Real.exp (c i * Zw i w) else 0) =
              ∑ w : Word d t, ∑ i ∈ s, (s.card : ℝ)⁻¹ *
                (if (P.bareRun w).isSome then mass d t * Real.exp (c i * Zw i w) else 0) := by
            simp_rw [mul_sum]; exact sum_comm
          rw [hrhs]
          refine sum_congr rfl fun w _ => ?_
          split_ifs
          · rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
          · simp
      _ ≤ (s.card : ℝ)⁻¹ * ∑ k ∈ s, N k :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun k hk' => hk k hk') (by positivity)
      _ = (∑ k ∈ s, N k) / s.card := by rw [div_eq_inv_mul]
  refine ⟨hpart1, ?_⟩
  intro Z cQ CQ a NR hcQ ha hAt V _ _ P n t hn R hR0 hQR
  have hQZ := Probe2A5.q1Word_of_isPathCostAt_le hd P t hAt hn
  have h := hpart1 V P t (Fin 2) Finset.univ Finset.univ_nonempty
    ![zWord P Z, R] ![cQ, a] ![2 * (2 * (n : ℝ) + 2) ^ CQ, NR] (min cQ a / 2)
    (fun k _ w _ => by
      fin_cases k
      · exact Probe2A5.zWord_nonneg P hAt w
      · exact hR0 w)
    (by positivity)
    (fun k _ => by
      simp only [card_univ, Fintype.card_fin, Nat.cast_ofNat]
      fin_cases k
      · simp only [Fin.zero_eta, Matrix.cons_val_zero]; linarith [min_le_left cQ a]
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]; linarith [min_le_right cQ a])
    (fun k _ => by
      fin_cases k
      · exact hQZ
      · exact hQR)
  simp only [Fin.sum_univ_two, card_univ, Fintype.card_fin, Nat.cast_ofNat,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h
  exact h

end CritFPTAS.SCB26.N
