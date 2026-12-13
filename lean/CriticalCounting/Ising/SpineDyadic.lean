import CriticalCounting.Ising.SpineScalar

/-! A single dyadic rounding step with a positive lower bound on the pooled denominator.

Integration notes (review). Scope (review 2026-12-13). This is standalone single-step arithmetic. `encode p a d = min(2^p, ⌊clipped a d / d·2^p⌋₊)` is a natural ≤ 2^p and `decode p n = min(2^p,n)/2^p` lies in [0,1] (`decode_unit`, `decode_zero`, `decode_one`). `down_eq` (0 < d) shows decode (encode p a d) = Exterior.down p (clipped a d / d). That is the value SpineScalar's Exterior.decode p (some (a,d)) returns; the identity is not stated as such. `rounded` takes real Q ≥ γ > 0, t ∈ [0,1], 2δ ≤ γ and rational a, d with |a − Q t| ≤ δ and |d − Q| ≤ δ, and proves |decode(encode) − t| ≤ 2δ/γ + 2^-p. This is SpineScalar's per-step errorStep bound (ratio_bound + down_bound) with Q, t, δ, γ real instead of rational, which is the form needed when Q is the real pooled denominator Σ_n rowIntegral and t is the real value of SpineTransferIntegral.ratio. The floor is on the pooled denominator only. Not proved or linked:
- the instance a ≈ Σ numerator_n, d ≈ Σ rowIntegral_n (SpineTransferOutput.pair_error);
- the floor Q ≥ γ (SpineCertified.stored_floor with SpineSchedule.floor_le, γ = 1/floorDen, positive rows of Z₀ only);
- the budgets 2δ ≤ γ and 2^-p ≤ δ/γ (SpineSchedule.scalar_budget is over ℝ and not composed);
- iteration along the route and error accumulation (the separate StrictSweep module, not installed);
- the signed channel;
- any link to SpineCascade's Checks/Oracle or to the γ of Pool.Swap.
This addresses SpineTransferIntegral open item (b) for a single step only. p is the column precision. It is unrelated to SpineStored's denominator table Z₀, which rounds masses down to 2^-(B+1). No module imports this file. StrictColumn.decode (ℕ → ℚ) and Exterior.decode (Option (ℚ×ℚ) → ℚ) share a short name. 'Dyadic' and 'bits' describe representation only; this project has no cost model.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-dyadic (sha256 36e9f2de...); rechecked here.
-/
namespace CriticalCounting.Ising.Spine.StrictColumn

def encode (p : ℕ) (a d : ℚ) : ℕ :=
  min (2^p) ⌊(Exterior.clipped a d / d) * (2:ℚ)^p⌋₊

def decode (p n : ℕ) : ℚ := (min (2^p) n : ℕ) / (2:ℚ)^p

theorem decode_unit (p n : ℕ) : (decode p n : ℝ) ∈ Set.Icc (0:ℝ) 1 := by
  unfold decode
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]
  refine ⟨by positivity, (div_le_one (by positivity : (0:ℝ)<2^p)).mpr ?_⟩
  have h := (Nat.cast_le (α := ℝ)).mpr (min_le_left ((2:ℕ)^p) n)
  rw [Nat.cast_pow, Nat.cast_ofNat] at h
  exact h

@[simp] theorem decode_zero (p : ℕ) : decode p 0 = 0 := by simp [decode]

@[simp] theorem decode_one (p : ℕ) : decode p (2^p) = 1 := by
  simp [decode]

theorem down_eq (p : ℕ) (a d : ℚ) (hd : 0 < d) :
    decode p (encode p a d) = Exterior.down p (Exterior.clipped a d / d) := by
  let r := Exterior.clipped a d / d
  have hr0 : 0 ≤ r := div_nonneg (le_min hd.le (le_max_left _ _)) hd.le
  have hr1 : r ≤ 1 := (div_le_one hd).mpr (min_le_left _ _)
  have hm : 0 < (2:ℚ)^p := by positivity
  have h : ⌊r * (2:ℚ)^p⌋₊ ≤ (2:ℕ)^p := by
    apply (Nat.cast_le (α:=ℚ)).mp
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact (Nat.floor_le (mul_nonneg hr0 hm.le)).trans (mul_le_of_le_one_left hm.le hr1)
  unfold decode encode Exterior.down
  rw [min_eq_right h, min_eq_right h]

/-- The exact denominator and reference action may be real. Only the
approximating pair and the new dyadic are rational. -/
theorem rounded (p : ℕ) {a d : ℚ} {Q t δ γ : ℝ} (hγ : 0 < γ) (hs : 2*δ ≤ γ)
    (hQ : γ ≤ Q) (ht : t ∈ Set.Icc (0:ℝ) 1) (ha : |(a:ℝ) - Q*t| ≤ δ)
    (hd : |(d:ℝ) - Q| ≤ δ) :
    |(decode p (encode p a d) : ℝ) - t| ≤ 2*δ/γ + 1/(2:ℝ)^p := by
  have hdp : 0 < (d:ℝ) := by linarith [(abs_le.mp hd).1]
  have hq : 0 < d := Rat.cast_pos.mp hdp
  have hQ0 := hγ.trans_le hQ
  have hN := mul_nonneg hQ0.le ht.1
  have hNQ := mul_le_of_le_one_right hQ0.le ht.2
  have hc : |(Exterior.clipped a d : ℝ) - Q*t| ≤ δ := by
    obtain ⟨hal,hau⟩ := abs_le.mp ha
    rw [abs_le, Exterior.clipped, Rat.cast_min, Rat.cast_max, Rat.cast_zero]
    constructor
    · rw [le_sub_iff_add_le]
      exact le_min (by linarith [(abs_le.mp hd).1])
        (le_trans (by linarith : -δ+Q*t ≤ (a:ℝ)) (le_max_right _ _))
    · rw [sub_le_iff_le_add]
      exact le_trans (min_le_right _ _) (max_le (by linarith) (by linarith))
  let u := Exterior.clipped a d / d
  let r := (u:ℝ)
  have hu : 0 ≤ u := div_nonneg (le_min hq.le (le_max_left _ _)) hq.le
  have hr0 : 0 ≤ r := Rat.cast_nonneg.mpr hu
  have hr1 : r ≤ 1 := by
    have hu1 : u ≤ 1 := (div_le_one hq).mpr (min_le_left _ _)
    change (u:ℝ) ≤ 1
    exact_mod_cast hu1
  have hr : r*d = (Exterior.clipped a d : ℝ) := by
    change ((Exterior.clipped a d / d : ℚ) : ℝ) * d = _
    rw [Rat.cast_div, div_mul_cancel₀ _ hdp.ne']
  have he : |r*(Q-d)| ≤ δ := by
    rw [abs_mul, abs_of_nonneg hr0, abs_sub_comm Q d]
    exact (mul_le_of_le_one_left (abs_nonneg _) hr1).trans hd
  have hrt : |r-t| ≤ 2*δ/γ := by
    rw [le_div_iff₀ hγ]
    calc
      _ ≤ |r-t| * Q := mul_le_mul_of_nonneg_left hQ (abs_nonneg _)
      _ = |(r-t)*Q| := by rw [abs_mul, abs_of_pos hQ0]
      _ = |((Exterior.clipped a d:ℝ)-Q*t)+r*(Q-d)| := by rw [← hr]; congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans ((add_le_add hc he).trans_eq (by ring))
  have hl : |(Exterior.down p u:ℝ)-r| ≤ 1/(2:ℝ)^p := by
    change |(Exterior.down p u:ℝ)-(u:ℝ)| ≤ _
    have hh : ((|Exterior.down p u - u| : ℚ):ℝ) ≤ ((1/(2:ℚ)^p : ℚ):ℝ) :=
      Rat.cast_le.mpr (Exterior.down_bound p hu).2
    have hpow : ((1 / (2:ℚ)^p : ℚ):ℝ) = 1 / (2:ℝ)^p := by
      rw [Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat]
    rw [Rat.cast_abs, Rat.cast_sub, hpow] at hh
    exact hh
  rw [down_eq p a d hq, add_comm]
  exact (abs_sub_le _ r _).trans (add_le_add hl hrt)

end CriticalCounting.Ising.Spine.StrictColumn
