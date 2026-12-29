import CritFPTAS.SCTiesDefs

/-!
# SC-TIES node proof: `preceding_string_bound` (`ties.md:48–49`, `combination.md:45`)
-/

noncomputable section

namespace CritFPTAS.SCTies.N

open Finset

private lemma geom_range_le_inv {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) (n : ℕ) :
    ∑ m ∈ range n, α ^ m ≤ (1 - α)⁻¹ := by
  have hpos : 0 < 1 - α := by linarith
  have hmul : (1 - α) * ∑ m ∈ range n, α ^ m = 1 - α ^ n := by
    induction n with
    | zero => simp
    | succ k ih =>
        rw [sum_range_succ, mul_add, ih]
        ring
  have hle : (1 - α) * ∑ m ∈ range n, α ^ m ≤ 1 := by
    rw [hmul]
    linarith [pow_nonneg h0 n]
  calc ∑ m ∈ range n, α ^ m
      = (1 - α)⁻¹ * ((1 - α) * ∑ m ∈ range n, α ^ m) := by field_simp [hpos.ne']
    _ ≤ (1 - α)⁻¹ * 1 := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpos.le)
    _ = (1 - α)⁻¹ := mul_one _

private lemma posComps_succ_sum (c q : ℝ) (j : ℕ) :
    ∑ gs ∈ posComps (j + 1), q ^ gs.length * Real.exp (-(c * (gs.sum : ℝ))) =
      ∑ m ∈ range (j + 1), (q * Real.exp (-(c * ((m + 1 : ℕ) : ℝ)))) *
        ∑ gs ∈ posComps (j - m), q ^ gs.length * Real.exp (-(c * (gs.sum : ℝ))) := by
  rw [posComps]
  have hdisj : (range (j + 1) : Set ℕ).PairwiseDisjoint
      (fun m => (posComps (j - m)).image ((m + 1) :: ·)) := by
    intro m₁ _ m₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro gs h1 h2
    obtain ⟨r₁, -, rfl⟩ := mem_image.mp h1
    obtain ⟨r₂, -, hEq⟩ := mem_image.mp h2
    have := (List.cons.inj hEq).1
    omega
  rw [sum_biUnion hdisj]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_image (fun _ _ _ _ h => (List.cons.inj h).2), mul_sum]
  refine sum_congr rfl fun gs _ => ?_
  simp only [List.length_cons, List.sum_cons, pow_succ', Nat.cast_add, Nat.cast_one]
  have hexp : Real.exp (-(c * (((m : ℝ) + 1) + (gs.sum : ℝ)))) =
      Real.exp (-(c * ((m : ℝ) + 1))) * Real.exp (-(c * (gs.sum : ℝ))) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]
  ring

/-- Preceding-string composition sum bound (`ties.md:48–49`, `combination.md:45`). -/
theorem preceding_string_bound_proof : PrecedingStringStmt := by
  intro c c' q hc' hcc' hq hρ
  set α := Real.exp (-(c - c'))
  have hα0 : 0 ≤ α := (Real.exp_pos _).le
  have hα1 : α < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1α : 0 < 1 - α := by linarith
  set ρ := q * α / (1 - α)
  have hboth : ∀ n : ℕ,
      (∑ gs ∈ posComps n, q ^ gs.length * Real.exp (-(c * (gs.sum : ℝ))) ≤
        Real.exp (-(c' * (n : ℝ)))) ∧
      (1 ≤ n → ∑ gs ∈ posComps n, q ^ gs.length * Real.exp (-(c * (gs.sum : ℝ))) ≤
        ρ * Real.exp (-(c' * (n : ℝ)))) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero =>
          constructor
          · simp [posComps]
          · intro h; omega
      | succ j =>
          have hstep : ∑ gs ∈ posComps (j + 1), q ^ gs.length * Real.exp (-(c * (gs.sum : ℝ))) ≤
              ρ * Real.exp (-(c' * ((j + 1 : ℕ) : ℝ))) := by
            rw [posComps_succ_sum]
            have hle1 : ∑ m ∈ range (j + 1), (q * Real.exp (-(c * ((m + 1 : ℕ) : ℝ)))) *
                  ∑ gs ∈ posComps (j - m), q ^ gs.length * Real.exp (-(c * (gs.sum : ℝ))) ≤
                ∑ m ∈ range (j + 1), (q * Real.exp (-(c * ((m + 1 : ℕ) : ℝ)))) *
                  Real.exp (-(c' * ((j - m : ℕ) : ℝ))) := by
              refine sum_le_sum fun m hm => ?_
              have hmj : m ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hm)
              exact mul_le_mul_of_nonneg_left (ih (j - m) (by omega)).1
                (mul_nonneg hq (Real.exp_pos _).le)
            have hrew : ∑ m ∈ range (j + 1), (q * Real.exp (-(c * ((m + 1 : ℕ) : ℝ)))) *
                  Real.exp (-(c' * ((j - m : ℕ) : ℝ))) =
                (q * α * Real.exp (-(c' * ((j + 1 : ℕ) : ℝ)))) * ∑ m ∈ range (j + 1), α ^ m := by
              rw [mul_sum]
              refine sum_congr rfl fun m hm => ?_
              have hmj : m ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hm)
              have hsub : ((j - m : ℕ) : ℝ) = (j : ℝ) - (m : ℝ) := Nat.cast_sub hmj
              have hαm : α ^ m = Real.exp (-(c - c') * (m : ℝ)) := by
                dsimp only [α]
                rw [← Real.exp_nat_mul]; congr 1; ring
              rw [hsub, hαm]
              dsimp only [α]
              have hexp1 : Real.exp (-(c * ((m + 1 : ℕ) : ℝ))) * Real.exp (-(c' * ((j : ℝ) - (m : ℝ)))) =
                  Real.exp (-(c - c')) * Real.exp (-(c' * ((j + 1 : ℕ) : ℝ))) *
                    Real.exp (-(c - c') * (m : ℝ)) := by
                rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
                congr 1; push_cast; ring
              calc q * Real.exp (-(c * ↑(m + 1))) * Real.exp (-(c' * (↑j - ↑m)))
                  = q * (Real.exp (-(c * ↑(m + 1))) * Real.exp (-(c' * (↑j - ↑m)))) := by ring
                _ = q * (Real.exp (-(c - c')) * Real.exp (-(c' * ↑(j + 1))) *
                      Real.exp (-(c - c') * ↑m)) := by rw [hexp1]
                _ = _ := by ring
            calc _ ≤ _ := hle1
              _ = (q * α * Real.exp (-(c' * ((j + 1 : ℕ) : ℝ)))) * ∑ m ∈ range (j + 1), α ^ m := hrew
              _ ≤ (q * α * Real.exp (-(c' * ((j + 1 : ℕ) : ℝ)))) * (1 - α)⁻¹ :=
                  mul_le_mul_of_nonneg_left (geom_range_le_inv hα0 hα1 (j + 1))
                    (mul_nonneg (mul_nonneg hq hα0) (Real.exp_pos _).le)
              _ = ρ * Real.exp (-(c' * ((j + 1 : ℕ) : ℝ))) := by
                  dsimp only [ρ]; ring
          refine ⟨hstep.trans ?_, fun _ => hstep⟩
          calc ρ * Real.exp (-(c' * ((j + 1 : ℕ) : ℝ)))
              ≤ 1 * Real.exp (-(c' * ((j + 1 : ℕ) : ℝ))) :=
                mul_le_mul_of_nonneg_right hρ (Real.exp_pos _).le
            _ = Real.exp (-(c' * ((j + 1 : ℕ) : ℝ))) := one_mul _
  exact ⟨fun j => (hboth j).1, fun j hj => (hboth j).2 hj⟩

end CritFPTAS.SCTies.N
