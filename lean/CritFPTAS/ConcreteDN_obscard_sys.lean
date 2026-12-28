import CritFPTAS.ConcreteDDefs

/-! # ConcreteD node proof: `obscard_sys` (`stops.md:42`) -/

namespace CritFPTAS.ConcreteD.N

open CritFPTAS.ConcreteD Finset

private lemma sum_range_pow_le {b : ℕ} (hb : 2 ≤ b) :
    ∀ g : ℕ, ∑ s ∈ range (g + 1), b ^ s ≤ b ^ (g + 1)
  | 0 => by simp; omega
  | g + 1 => by
    rw [sum_range_succ]
    calc (∑ s ∈ range (g + 1), b ^ s) + b ^ (g + 1)
        ≤ b ^ (g + 1) + b ^ (g + 1) := Nat.add_le_add_right (sum_range_pow_le hb g) _
      _ = 2 * b ^ (g + 1) := (two_mul _).symm
      _ ≤ b * b ^ (g + 1) := Nat.mul_le_mul_right _ hb
      _ = b ^ (g + 2) := (pow_succ' b (g + 1)).symm

/-- `|{y : |y| ≤ g}| ≤ (d+1)^{g+1}` (`stops.md:42`). -/
theorem obscard_sys_proof {d : ℕ} (hd : 2 ≤ d) : ObsCardSysStmt d := by
  intro V _ _ G _ v N Cm Cp M Nst src Cobs Cg hCobs hCg i g
  have hcard : ((sysOf G v N Cm Cp M Nst src).obs i g).card ≤ (d + 1) ^ (g + 1) := by
    dsimp only [sysOf]
    refine card_image_le.trans ?_
    let S := (src.rows.T i).S
    calc (S.filter _).card
        ≤ ((range (g + 1)).biUnion (fun s => S.filter (fun y => y.length = s))).card := by
          refine card_le_card (fun y hy => ?_)
          rcases mem_filter.mp hy with ⟨hyS, hlen⟩
          exact mem_biUnion.mpr ⟨y.length, mem_range.mpr (Nat.lt_succ_of_le hlen),
            mem_filter.mpr ⟨hyS, rfl⟩⟩
      _ ≤ ∑ s ∈ range (g + 1), (S.filter (fun y => y.length = s)).card := card_biUnion_le
      _ ≤ ∑ s ∈ range (g + 1), (d + 1) ^ s := by
          refine sum_le_sum (fun s _ => ?_)
          simpa only [Fintype.card_fin] using Finset.card_filter_length_eq_le (T := S) (s := s)
      _ ≤ (d + 1) ^ (g + 1) := sum_range_pow_le (by omega) g
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hexp : ((d : ℝ) + 1) ^ g ≤ Real.exp (Cg * (g : ℝ)) := by
    rw [← Real.exp_log hd1, ← Real.exp_nat_mul, mul_comm (g : ℝ)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hCg (Nat.cast_nonneg g))
  calc (((sysOf G v N Cm Cp M Nst src).obs i g).card : ℝ)
      ≤ (((d + 1) ^ (g + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hcard
    _ = ((d : ℝ) + 1) * ((d : ℝ) + 1) ^ g := by push_cast; rw [pow_succ']
    _ ≤ Cobs * Real.exp (Cg * (g : ℝ)) :=
        mul_le_mul hCobs hexp (by positivity) (by linarith)

end CritFPTAS.ConcreteD.N
