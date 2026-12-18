import CriticalCounting.Walks.Prop31.Final.Poly

/-!
# Walks Prop 3.1, lane L18 (Final): combining the bounds of the five terms of (eq:one)

Blueprint B4.4 ("B4.2.14 reduces to (eq:remaining): `𝒮M_t² ⪯ 1`, `𝒮(M_t^{2−r}H_{pt}) ⪯ 1`,
`𝒮(E_γΣ I_s) ⪯ 1`"). The right-hand side of `oneWord_wiredC` has the shape
`X·Cr·τR·B₁₂ + X·B₃ + Y·B₁ + X·Cr·εB + Err`; with polynomial bounds of the factors and
`X·Cr·εB ≤ 1`, `Err ≤ 2` it is at most `c · L^k`.

## Main statement
* **`rhs_PB`**.
-/

noncomputable section

namespace CriticalCounting.Walks.Prop31.Final

/-- **The five terms of (eq:one) combined.** -/
theorem rhs_PB {L X Cr τR B12 B3 Y B1 εB Err : ℝ} (hL : 1 ≤ L)
    {cX c2 c3 c4 c5 c6 c7 : ℝ} {kX k2 k3 k4 k5 k6 k7 : ℕ}
    (hX0 : 0 ≤ X) (hCr0 : 0 ≤ Cr) (hτR0 : 0 ≤ τR) (hB120 : 0 ≤ B12) (hY0 : 0 ≤ Y) (hB10 : 0 ≤ B1)
    (hcX : 0 ≤ cX) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3) (hc6 : 0 ≤ c6)
    (hX : PB X L cX kX) (hCr : PB Cr L c2 k2) (hτR : PB τR L c3 k3) (hB12 : PB B12 L c4 k4)
    (hB3 : PB B3 L c5 k5) (hY : PB Y L c6 k6) (hB1 : PB B1 L c7 k7)
    (hT4 : X * Cr * εB ≤ 1) (hErr : Err ≤ 2) (hc5 : 0 ≤ c5) :
    PB (X * Cr * τR * B12 + X * B3 + Y * B1 + X * Cr * εB + Err) L
      (cX * c2 * c3 * c4 + cX * c5 + c6 * c7 + 3) (kX + k2 + k3 + k4 + kX + k5 + k6 + k7) := by
  have hL0 : 0 ≤ L := by linarith
  set K := kX + k2 + k3 + k4 + kX + k5 + k6 + k7
  have h1 : PB (X * Cr * τR * B12) L (cX * c2 * c3 * c4) (kX + k2 + k3 + k4) :=
    (((hX.mul hCr hX0 hCr0 hcX).mul hτR (mul_nonneg hX0 hCr0) hτR0 (mul_nonneg hcX hc2)).mul
      hB12 (mul_nonneg (mul_nonneg hX0 hCr0) hτR0) hB120
      (mul_nonneg (mul_nonneg hcX hc2) hc3))
  have hc5' : 0 ≤ c5 * L ^ k5 := mul_nonneg hc5 (pow_nonneg (by linarith) _)
  have h2 : PB (X * B3) L (cX * c5) (kX + k5) := by
    unfold PB at hX hB3 ⊢
    calc X * B3 ≤ X * (c5 * L ^ k5) := mul_le_mul_of_nonneg_left hB3 hX0
      _ ≤ (cX * L ^ kX) * (c5 * L ^ k5) := mul_le_mul_of_nonneg_right hX hc5'
      _ = cX * c5 * L ^ (kX + k5) := by rw [pow_add]; ring
  have h3 : PB (Y * B1) L (c6 * c7) (k6 + k7) := hY.mul hB1 hY0 hB10 hc6
  have hc4 : 0 ≤ c4 := by
    have := hB12; unfold PB at this
    by_contra h; push Not at h
    have : c4 * L ^ k4 < 0 := mul_neg_of_neg_of_pos h (pow_pos (by linarith) k4)
    linarith
  have hc5 : 0 ≤ c5 := by
    have := hB3; unfold PB at this
    by_contra h; push Not at h
    have : c5 * L ^ k5 < 0 := mul_neg_of_neg_of_pos h (pow_pos (by linarith) k5)
    linarith
  have hc7 : 0 ≤ c7 := by
    have := hB1; unfold PB at this
    by_contra h; push Not at h
    have : c7 * L ^ k7 < 0 := mul_neg_of_neg_of_pos h (pow_pos (by linarith) k7)
    linarith
  have hk1 : kX + k2 + k3 + k4 ≤ K := by omega
  have hk2 : kX + k5 ≤ K := by omega
  have hk3 : k6 + k7 ≤ K := by omega
  have g1 := h1.raise (by positivity) hL hk1
  have g2 := h2.raise (mul_nonneg hcX hc5) hL hk2
  have g3 := h3.raise (mul_nonneg hc6 hc7) hL hk3
  have hLK : 1 ≤ L ^ K := one_le_pow₀ hL
  unfold PB at g1 g2 g3 ⊢
  nlinarith

/-- **The right-hand side of `oneWord_le_rhs` in its literal shape.** -/
theorem rhs_shape {L N1 Ccv cRc Crb Cr τi R1 B1v B2v cc th cMc εc Sl Err : ℝ} (hL : 1 ≤ L)
    {cX c2 c3 c4 c5 c6 c7 : ℝ} {kX k2 k3 k4 k5 k6 k7 : ℕ}
    (hX0 : 0 ≤ 6 * N1 * Ccv * cRc * Crb) (hCr0 : 0 ≤ Cr) (hτR0 : 0 ≤ τi * R1)
    (hB120 : 0 ≤ B1v + B2v) (hY0 : 0 ≤ 6 * N1 * Ccv * cMc) (hB10 : 0 ≤ B1v)
    (hc5 : 0 ≤ c5)
    (hcX : 0 ≤ cX) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3) (hc6 : 0 ≤ c6)
    (hX : PB (6 * N1 * Ccv * cRc * Crb) L cX kX) (hCr : PB Cr L c2 k2) (hτR : PB (τi * R1) L c3 k3)
    (hB12 : PB (B1v + B2v) L c4 k4) (hB3 : PB (B1v + cc * th) L c5 k5)
    (hY : PB (6 * N1 * Ccv * cMc) L c6 k6) (hB1 : PB B1v L c7 k7)
    (hT4 : 6 * N1 * Ccv * cRc * Crb * Cr * (εc * (B1v + Sl)) ≤ 1) (hErr : Err ≤ 2) :
    6 * N1 * Ccv * cRc * Crb * Cr * τi * R1 * (B1v + B2v) +
        6 * N1 * Ccv * cRc * Crb * (B1v + cc * th) +
        6 * N1 * Ccv * cMc * B1v +
        6 * N1 * Ccv * cRc * Crb * Cr * εc * (B1v + Sl) + Err ≤
      (cX * c2 * c3 * c4 + cX * c5 + c6 * c7 + 3) * L ^ (kX + k2 + k3 + k4 + kX + k5 + k6 + k7) := by
  have h := rhs_PB hL hX0 hCr0 hτR0 hB120 hY0 hB10 hcX hc2 hc3 hc6 hX hCr hτR hB12 hB3 hY hB1
    hT4 hErr hc5
  unfold PB at h
  refine le_trans (le_of_eq ?_) h
  ring

end CriticalCounting.Walks.Prop31.Final
