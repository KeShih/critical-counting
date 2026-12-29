import Ising64.Prefix

/-! Rounding is inward and costs at most one copy of the per-edge error. -/
namespace FPTASBoth.Ising.Explicit
open CriticalCounting.Threshold.Spin CriticalCounting.Threshold.Spin.Fast
open CriticalCounting.Walks.Cost CriticalCounting.Ising.Cost

variable {x : ℚ} {s m q : ℕ}

theorem brackets (s : ℕ) (hx : 1/3 ≤ x ∧ x ≤ 3) :
    ((top s x:ℚ) - margin s x) / bottom s x ≤ x ∧
      x ≤ ((top s x:ℚ) + margin s x) / bottom s x := by
  have hb : (0:ℚ) < bottom s x := by exact_mod_cast bottom_pos s x
  rw [div_le_iff₀ hb,le_div_iff₀ hb]
  exact window s hx

theorem rounded_band (s : ℕ) {Δ : ℕ} (hd : 3 ≤ Δ)
    (h : ((Δ:ℚ)-2)/Δ ≤ x ∧ x ≤ (Δ:ℚ)/(Δ-2)) :
    ((Δ:ℚ)-2)/Δ ≤ rounded s x ∧ rounded s x ≤ (Δ:ℚ)/(Δ-2) := by
  obtain ⟨hl,hr⟩ := brackets s (band_bounds hd h)
  have h3 : (3:ℚ) ≤ Δ := by exact_mod_cast hd
  have hlo : ((Δ:ℚ)-2)/Δ ≤ 1 := (div_le_iff₀ (by linarith)).2 (by linarith)
  have hhi : 1 ≤ (Δ:ℚ)/(Δ-2) := (le_div_iff₀ (by linarith)).2 (by linarith)
  exact ⟨le_max_of_le_right (le_min hlo (h.1.trans hr)),
    max_le (hl.trans h.2) ((min_le_left _ _).trans hhi)⟩

theorem rounded_gap (s : ℕ) (hx : 1/3 ≤ x ∧ x ≤ 3) :
    |rounded s x - x| * bottom s x ≤ 2 * (margin s x:ℚ) := by
  have hb : (0:ℚ) < bottom s x := by exact_mod_cast bottom_pos s x
  obtain ⟨hl,hr⟩ := brackets s hx
  obtain ⟨hl',hr'⟩ := window s hx
  have h₁ := (div_le_iff₀ hb).mp
    (show ((top s x:ℚ) - margin s x) / bottom s x ≤ rounded s x from le_max_left _ _)
  have h₂ := (le_div_iff₀ hb).mp
    (show rounded s x ≤ ((top s x:ℚ) + margin s x) / bottom s x from
      max_le (hl.trans hr) (min_le_right _ _))
  rw [← abs_of_pos hb,← abs_mul,sub_mul]
  exact abs_le.mpr ⟨by linarith only [h₁,hr'], by linarith only [h₂,hl']⟩

theorem margin_bound (h : (m+1)*(q+1) ≤ unitSize s ^ 2) (x : ℚ) :
    3 * margin s x * divisor m q ≤ bottom s x := by
  by_cases hz : shift s x = 0
  · simp [margin,hz]
  · rw [margin,ite_eq_right hz,divisor]
    refine le_trans ?_ (bottom_lo hz)
    nlinarith only [h,Nat.zero_le (unitSize s ^ 2)]

theorem rounded_error (h : (m+1)*(q+1) ≤ unitSize s ^ 2)
    (hx : 1/3 ≤ x ∧ x ≤ 3) :
    |rounded s x / x - 1| ≤ 2 / (divisor m q:ℚ) := by
  have hp : 0 < x := by linarith [hx.1]
  have hb : (0:ℚ) < bottom s x := by exact_mod_cast bottom_pos s x
  have hd : (0:ℚ) < divisor m q := by exact_mod_cast divisor_pos _ _
  have hm : 3 * (margin s x:ℚ) * divisor m q ≤ bottom s x := by
    exact_mod_cast margin_bound h x
  rw [div_sub_one hp.ne',abs_div,abs_of_pos hp,div_le_div_iff₀ hp hd]
  apply le_of_mul_le_mul_right _ hb
  linarith only [mul_le_mul_of_nonneg_right (rounded_gap s hx) hd.le,hm,
    mul_le_mul_of_nonneg_right hx.1 hb.le]

theorem rounded_small (s : ℕ) (hx : 1/3 ≤ x ∧ x ≤ 3) :
    sizeQ (rounded s x) ≤ 4*s+24 := by
  have hb : 0 < bottom s x := bottom_pos s x
  have htop := top_hi s hx
  have hbot := bottom_hi s x
  have hm : margin s x ≤ 4 := by unfold margin; split <;> decide
  have hu : top s x + margin s x ≤ 2^(s*2+13) := by
    have hk : 4 ≤ 2^(s*2+12) := Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) (by omega : 2 ≤ s*2+12)
    rw [pow_succ]
    omega
  have hD : (bottom s x).size ≤ s*2+10 := Nat.size_le.mpr hbot
  have hB : (top s x + margin s x).size ≤ s*2+14 :=
    (Nat.size_le_size hu).trans_eq Nat.size_pow
  have hL := ((Wit.natCast (top s x)).sub (Wit.natCast (margin s x))).mul (Wit.inv_nat hb)
  have hR := ((Wit.natCast (top s x)).add (Wit.natCast (margin s x))).mul (Wit.inv_nat hb)
  rw [one_mul,mul_one,← div_eq_mul_inv] at hL hR
  unfold rounded
  rcases max_choice (((top s x:ℚ) - margin s x) / bottom s x) (min 1 (((top s x:ℚ) + margin s x) / bottom s x)) with hl|hl
  · rw [hl]
    exact hL.sizeQ_le.trans (by omega)
  rw [hl]
  rcases min_choice 1 (((top s x:ℚ) + margin s x) / bottom s x) with hu|hu
  · rw [hu]
    exact Wit.one.sizeQ_le.trans (by norm_num [Nat.size_one])
  rw [hu]
  exact hR.sizeQ_le.trans (by omega)

#print axioms rounded_error
#print axioms rounded_small
end FPTASBoth.Ising.Explicit
