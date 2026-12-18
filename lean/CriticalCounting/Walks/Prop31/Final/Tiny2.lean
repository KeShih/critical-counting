import CriticalCounting.Walks.Prop31.Final.ErrTot

/-!
# Walks Prop 3.1, lane L18 (Final): the remaining small terms of (eq:one)

* `T4_le`: the cutoff term `X · C_M^r · ε_cut (B₁ + Σ_p µ(p) Σ_j ℓ_j)` is `≤ 1` (`ε_cut = (n+1)e^{-L⁴}`);
* `t1_le`: `δ_J Σ_j ℓ_j ≤ 1` (`δ_J = 2(n+2)e^{-L²}`);
* `third_tiny_le`: the small part of `thirdRHS_le` is `≤ 1`.
All for `L` above explicit thresholds, with `n + 2 ≤ e^L`.
-/

noncomputable section

open Real

namespace CriticalCounting.Walks.Prop31.Final

variable {L : ℝ}

lemma exp_mul_le_of_le (hL1 : 1 ≤ L) {a : ℝ} (ha : 0 ≤ a) {k : ℕ} : 1 ≤ L ^ k * exp (a * L) :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL1) (one_le_exp (by positivity))

/-- **The cutoff term.** -/
lemma T4_le (hL1 : 1 ≤ L) {X Cr B1 Sl εc cX c2 c7 : ℝ} {kX k7 : ℕ}
    (hX0 : 0 ≤ X) (hX : X ≤ cX * L ^ kX) (hCr0 : 0 ≤ Cr) (hCr : Cr ≤ c2 * L ^ 8)
    (hB10 : 0 ≤ B1) (hB1 : B1 ≤ c7 * L ^ k7) (hSl0 : 0 ≤ Sl) (hSl : Sl ≤ 2 * exp (3 * L))
    (hεc0 : 0 ≤ εc) (hεc : εc ≤ exp L * exp (-(L ^ 4)))
    (hthr : 2 + 4 + cX * c2 * (c7 + 2) * ((kX + 8 + k7).factorial : ℝ) ≤ L) :
    X * Cr * (εc * (B1 + Sl)) ≤ 1 := by
  have hL0 : 0 ≤ L := by linarith
  have hcX : 0 ≤ cX := by
    by_contra h; push Not at h
    have : cX * L ^ kX < 0 := mul_neg_of_neg_of_pos h (by positivity)
    linarith
  have hc2 : 0 ≤ c2 := by
    by_contra h; push Not at h
    have : c2 * L ^ 8 < 0 := mul_neg_of_neg_of_pos h (by positivity)
    linarith
  have hc7 : 0 ≤ c7 := by
    by_contra h; push Not at h
    have : c7 * L ^ k7 < 0 := mul_neg_of_neg_of_pos h (by positivity)
    linarith
  have he3 : 1 ≤ exp (3 * L) := one_le_exp (by positivity)
  have hLk : 1 ≤ L ^ k7 := one_le_pow₀ hL1
  have hBS : B1 + Sl ≤ (c7 + 2) * L ^ k7 * exp (3 * L) := by
    have : c7 * L ^ k7 ≤ c7 * L ^ k7 * exp (3 * L) := le_mul_of_one_le_right (by positivity) he3
    have : 2 * exp (3 * L) ≤ 2 * L ^ k7 * exp (3 * L) := by
      have := mul_le_mul_of_nonneg_right hLk (by positivity : (0 : ℝ) ≤ 2 * exp (3 * L)); nlinarith
    nlinarith
  have hfin := tiny_sq (c := cX * c2 * (c7 + 2)) (b := 4) (by positivity) (by norm_num)
    (kX + 8 + k7) (L := L) (by linarith)
  have e4 : exp L * exp (3 * L) = exp (4 * L) := by rw [← exp_add]; ring_nf
  have hneg := exp_neg_four_le hL1
  calc X * Cr * (εc * (B1 + Sl))
      ≤ (cX * L ^ kX) * (c2 * L ^ 8) * ((exp L * exp (-(L ^ 4))) *
          ((c7 + 2) * L ^ k7 * exp (3 * L))) := by gcongr
    _ = cX * c2 * (c7 + 2) * L ^ (kX + 8 + k7) * (exp L * exp (3 * L)) * exp (-(L ^ 4)) := by
        rw [pow_add, pow_add]; ring
    _ ≤ cX * c2 * (c7 + 2) * L ^ (kX + 8 + k7) * exp (4 * L) * exp (-(L ^ 2)) := by
        rw [e4]; gcongr
    _ ≤ 1 := hfin

/-- **`δ_J Σ_j ℓ_j ≤ 1`.** -/
lemma t1_le (hL9 : 9 ≤ L) {n : ℕ} (hne : (n : ℝ) + 2 ≤ exp L) {Sl : ℝ} (hSl0 : 0 ≤ Sl)
    (hSl : Sl ≤ 2 * ((n : ℝ) + 2) ^ 2) :
    2 * ((n : ℝ) + 2) * exp (-(L ^ 2)) * Sl ≤ 1 := by
  have h := tiny_sq (c := 4) (b := 3) (by norm_num) (by norm_num) 0 (L := L) (by simp; linarith)
  have hn2 : ((n : ℝ) + 2) ^ 3 ≤ exp (3 * L) := by
    calc ((n : ℝ) + 2) ^ 3 ≤ exp L ^ 3 := pow_le_pow_left₀ (by positivity) hne 3
      _ = exp (3 * L) := by rw [← exp_nat_mul]; norm_num
  have hp := (exp_pos (-(L ^ 2))).le
  calc 2 * ((n : ℝ) + 2) * exp (-(L ^ 2)) * Sl ≤ 2 * ((n : ℝ) + 2) * exp (-(L ^ 2)) *
        (2 * ((n : ℝ) + 2) ^ 2) := by gcongr
    _ = 4 * ((n : ℝ) + 2) ^ 3 * exp (-(L ^ 2)) := by ring
    _ ≤ 4 * exp (3 * L) * exp (-(L ^ 2)) := by gcongr
    _ = 4 * L ^ 0 * exp (3 * L) * exp (-(L ^ 2)) := by ring
    _ ≤ 1 := h

/-- The constant of `third_tiny_le`. -/
def cTT (cM8 cS cK cEb : ℝ) : ℝ := 6 * cM8 * cS * cK + 24 * cM8 + 2 * cEb + 40 * cM8 * cS ^ 2 * cK

set_option maxHeartbeats 1000000 in
/-- **The small part of the third term.** -/
lemma third_tiny_le (hL1 : 1 ≤ L) {n : ℕ} (hne : (n : ℝ) + 2 ≤ exp L)
    {M S ε₀ Kmx Sl Eb NJ' cM8 cS cK cEb : ℝ} {kM kS : ℕ} {H : ℕ}
    (hM0 : 0 ≤ M) (hM : M ≤ cM8 * L ^ kM) (hS0 : 0 ≤ S) (hS : S ≤ cS * L ^ kS)
    (hε : ε₀ = 2 * ((n : ℝ) + 2) * exp (-(L ^ 2))) (hK0 : 0 ≤ Kmx) (hK : Kmx ≤ cK * L)
    (hSl0 : 0 ≤ Sl) (hSl : Sl ≤ 2 * ((n : ℝ) + 2) ^ 2) (hEb0 : 0 ≤ Eb)
    (hEb : Eb ≤ cEb * L ^ 12 * ((n : ℝ) + 2) ^ 2 * exp (-(L ^ 2))) (hH : (H : ℝ) ≤ (n : ℝ) + 2)
    (hNJ0 : 0 ≤ NJ') (hNJ : NJ' ≤ 10 * ((n : ℝ) + 2) * S)
    (hthr : 2 + 5 + cTT cM8 cS cK cEb * ((kM + 2 * kS + 12).factorial : ℝ) ≤ L) :
    M * 1 * S * ε₀ * ((n : ℝ) * n * Kmx + n * n * Kmx * Sl) +
        M * (12 * (n : ℝ) ^ 2 * exp (-(1 * L ^ 4)) * Sl) + |Eb| * (Sl * H) +
        2 * (M * S * (ε₀ * n * Kmx * NJ')) ≤ 1 := by
  have hL0 : 0 ≤ L := by linarith
  have pos : ∀ {c : ℝ} {k : ℕ} {x : ℝ}, 0 ≤ x → x ≤ c * L ^ k → 0 ≤ c := by
    intro c k x hx h
    by_contra hc; push Not at hc
    have : c * L ^ k < 0 := mul_neg_of_neg_of_pos hc (by positivity)
    linarith
  have hcM := pos hM0 hM
  have hcS := pos hS0 hS
  have hcK : 0 ≤ cK := by
    by_contra hc; push Not at hc
    have : cK * L < 0 := mul_neg_of_neg_of_pos hc (by linarith)
    linarith
  have hcEb : 0 ≤ cEb := by
    by_contra hc; push Not at hc
    have : cEb * L ^ 12 * ((n : ℝ) + 2) ^ 2 * exp (-(L ^ 2)) < 0 := by
      have : 0 < L ^ 12 * ((n : ℝ) + 2) ^ 2 * exp (-(L ^ 2)) := by positivity
      nlinarith
    linarith
  set e := exp L with he
  have he1 : 1 ≤ e := one_le_exp hL0
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn : (n : ℝ) ≤ e := by linarith
  have hE := (exp_pos (-(L ^ 2))).le
  set K := kM + 2 * kS + 12
  have hLK : ∀ k, k ≤ K → L ^ k ≤ L ^ K := fun k hk => pow_le_pow_right₀ hL1 hk
  have e5 : e ^ 5 = exp (5 * L) := by rw [he, ← exp_nat_mul]; norm_num
  have he5 : ∀ j, j ≤ 5 → e ^ j ≤ e ^ 5 := fun j hj => pow_le_pow_right₀ he1 hj
  have hε' : ε₀ ≤ 2 * e * exp (-(L ^ 2)) := by rw [hε]; gcongr
  have hε0 : 0 ≤ ε₀ := by rw [hε]; positivity
  have hSl' : Sl ≤ 2 * e ^ 2 := hSl.trans (by gcongr)
  have hL4 := exp_neg_four_le hL1
  have h4' : exp (-(1 * L ^ 4)) ≤ exp (-(L ^ 2)) := by rw [one_mul]; exact hL4
  -- piece 1
  have p1 : M * 1 * S * ε₀ * ((n : ℝ) * n * Kmx + n * n * Kmx * Sl) ≤
      6 * cM8 * cS * cK * L ^ K * exp (5 * L) * exp (-(L ^ 2)) := by
    have hx : (n : ℝ) * n * Kmx + n * n * Kmx * Sl ≤ e * e * (cK * L) * (1 + 2 * e ^ 2) := by
      have : (n : ℝ) * n * Kmx + n * n * Kmx * Sl = (n : ℝ) * n * Kmx * (1 + Sl) := by ring
      rw [this]
      gcongr
    calc M * 1 * S * ε₀ * ((n : ℝ) * n * Kmx + n * n * Kmx * Sl)
        ≤ (cM8 * L ^ kM) * 1 * (cS * L ^ kS) * (2 * e * exp (-(L ^ 2))) *
            (e * e * (cK * L) * (1 + 2 * e ^ 2)) := by gcongr
      _ ≤ (cM8 * L ^ kM) * 1 * (cS * L ^ kS) * (2 * e * exp (-(L ^ 2))) *
            (e * e * (cK * L) * (3 * e ^ 2)) := by
          gcongr; nlinarith [one_le_pow₀ (n := 2) he1]
      _ = 6 * cM8 * cS * cK * (L ^ kM * L ^ kS * L) * e ^ 5 * exp (-(L ^ 2)) := by ring
      _ ≤ 6 * cM8 * cS * cK * L ^ K * e ^ 5 * exp (-(L ^ 2)) := by
          gcongr
          rw [← pow_add, ← pow_succ]; exact hLK _ (by omega)
      _ = _ := by rw [e5]
  -- piece 2
  have p2 : M * (12 * (n : ℝ) ^ 2 * exp (-(1 * L ^ 4)) * Sl) ≤
      24 * cM8 * L ^ K * exp (5 * L) * exp (-(L ^ 2)) := by
    calc M * (12 * (n : ℝ) ^ 2 * exp (-(1 * L ^ 4)) * Sl)
        ≤ (cM8 * L ^ kM) * (12 * e ^ 2 * exp (-(L ^ 2)) * (2 * e ^ 2)) := by gcongr
      _ = 24 * cM8 * L ^ kM * e ^ 4 * exp (-(L ^ 2)) := by ring
      _ ≤ 24 * cM8 * L ^ K * e ^ 5 * exp (-(L ^ 2)) := by
          gcongr
          · omega
          · norm_num
      _ = _ := by rw [e5]
  -- piece 3
  have p3 : |Eb| * (Sl * H) ≤ 2 * cEb * L ^ K * exp (5 * L) * exp (-(L ^ 2)) := by
    rw [abs_of_nonneg hEb0]
    calc Eb * (Sl * H) ≤ (cEb * L ^ 12 * e ^ 2 * exp (-(L ^ 2))) * (2 * e ^ 2 * e) := by
          gcongr
          · exact hEb.trans (by gcongr)
          · linarith
      _ = 2 * cEb * L ^ 12 * e ^ 5 * exp (-(L ^ 2)) := by ring
      _ ≤ 2 * cEb * L ^ K * e ^ 5 * exp (-(L ^ 2)) := by gcongr; omega
      _ = _ := by rw [e5]
  -- piece 4
  have p4 : 2 * (M * S * (ε₀ * n * Kmx * NJ')) ≤
      40 * cM8 * cS ^ 2 * cK * L ^ K * exp (5 * L) * exp (-(L ^ 2)) := by
    calc 2 * (M * S * (ε₀ * n * Kmx * NJ'))
        ≤ 2 * ((cM8 * L ^ kM) * (cS * L ^ kS) * ((2 * e * exp (-(L ^ 2))) * e * (cK * L) *
            (10 * e * (cS * L ^ kS)))) := by
          gcongr
          exact hNJ.trans (by gcongr)
      _ = 40 * cM8 * cS ^ 2 * cK * (L ^ kM * L ^ kS * L ^ kS * L) * e ^ 3 * exp (-(L ^ 2)) := by
          ring
      _ ≤ 40 * cM8 * cS ^ 2 * cK * L ^ K * e ^ 5 * exp (-(L ^ 2)) := by
          gcongr
          · rw [← pow_add, ← pow_add, ← pow_succ]; exact hLK _ (by omega)
          · norm_num
      _ = _ := by rw [e5]
  have hfin := tiny_sq (c := cTT cM8 cS cK cEb) (b := 5) (by unfold cTT; positivity) (by norm_num)
    K (L := L) (by linarith)
  have hsum : 6 * cM8 * cS * cK * L ^ K * exp (5 * L) * exp (-(L ^ 2)) +
      24 * cM8 * L ^ K * exp (5 * L) * exp (-(L ^ 2)) +
      2 * cEb * L ^ K * exp (5 * L) * exp (-(L ^ 2)) +
      40 * cM8 * cS ^ 2 * cK * L ^ K * exp (5 * L) * exp (-(L ^ 2)) =
      cTT cM8 cS cK cEb * L ^ K * exp (5 * L) * exp (-(L ^ 2)) := by unfold cTT; ring
  linarith

end CriticalCounting.Walks.Prop31.Final
