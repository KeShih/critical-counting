import CriticalCounting.Walks.Prop31.Final.Small
import CriticalCounting.Walks.Prop31.Final.MConv

/-!
# Walks Prop 3.1, lane L18 (Final): the constants of Proposition 6.1

Blueprint B4.4 ("There is a fixed exponent `C₁` (depending on `d` and on the fixed exponents of the
polynomials `S`, of I5, I7, I9, I10, I11) and constants `C_β, K_β, C_α, K_α`"). All constants below
depend only on `d`, on the exponents `c_S, K_S` of `S = c_S L^{K_S}`, and on the existential
constants of lanes L9/L15/L16/L18-J (`C₈, K₈` of (eq:join), `C_m` of L9's `mDiv` lift); none depends
on `L`, `n`, the graph, the start, the prior or the input.

## Contents
* the polynomial bounds `cX, kX, …, cT, kT` of the five terms of (eq:one);
* the exponents `Cβf`, `Cαf` of the smallness thresholds `β ≤ L^{-C_β}`, `α ≤ (β/L)^{C_α}`.
-/

noncomputable section

open Real

namespace CriticalCounting.Walks.Prop31.Final

open CriticalCounting.Walks.Prop31 CriticalCounting.Walks.Prop31.Moment
  CriticalCounting.HardCore.Walk CriticalCounting.Walks.Prop31.Predict

variable (d : ℕ) (hd : 2 ≤ d) (cS : ℝ) (KS : ℕ) (C₈ : ℝ) (K₈ : ℕ) (Cm : ℝ)

/-- `M = calK(b) C₈ L^{K₈} ≤ cM8 L^{8+K₈}`. -/
def cM8 : ℝ := (64 * exp 5 * cbf d ^ 2) ^ 2 * C₈
/-- `R₀ + 1 ≤ cR1 L⁴`. -/
def cR1 : ℝ := (4 * AngularLoss.decayDen d + 3) * cbf d ^ 2
/-- The main part of the third term: `≤ cmain L^{16+K₈} S²`. -/
def cmain : ℝ := cM8 d C₈ * cR1 d * (6003 * bubbleConst d + 24 + 20 * bubbleConst d)

/-- `X = 6(N+1)C_cv coefR C_rb`. -/
def cX : ℝ := 6 * (cNf d * cS) * convR d ^ 2 * cCR d Cm * cCrb d hd
def kX : ℕ := 4 + KS + 0 + 22 + (3 * (2 * (2 * d + 4)) + 2 + 4)
/-- `C_M^r`. -/
def c2 : ℝ := (320 * exp 5 * cbf d ^ 2) ^ 2
/-- `τ₀⁻¹ (R₀ + 1)`. -/
def c3 : ℝ := 256 * d * cbf d ^ 2 * cR1 d
/-- `B₁`. -/
def c7 : ℝ := 2 * (d + 1) * (64 * exp 5 * cbf d ^ 2) ^ 2 * C₈ * cS
def k7 : ℕ := 8 + K₈ + KS
/-- `B₁ + B₂`. -/
def c4 : ℝ := c7 d cS C₈ + 16 * greenPowConst d * exp 4 * cS
/-- `B₁ + c_M · thirdRHS`. -/
def c5 : ℝ := c7 d cS C₈ + 128 * d * (d + 1) * cbf d ^ 2 * (cmain d C₈ * cS ^ 2 + 1)
def k5 : ℕ := 4 + (16 + K₈ + 2 * KS)
/-- `Y = 6(N+1)C_cv coefM`. -/
def c6 : ℝ := 6 * (cNf d * cS) * convR d ^ 2 * cCMf d Cm
def k6 : ℕ := 4 + KS + 0 + 12

/-- **The polynomial bound of (eq:one)**: `oneWord ≤ cT L^{kT}`. -/
def cT : ℝ := cX d hd cS Cm * c2 d * c3 d * c4 d cS C₈ + cX d hd cS Cm * c5 d cS C₈ +
  c6 d cS Cm * c7 d cS C₈ + 3
def kT : ℕ := kX d KS + 8 + 8 + k7 KS K₈ + kX d KS + k5 KS K₈ + k6 KS + k7 KS K₈

/-- The exponent `C_α = K_S + 6`. -/
def Cαf : ℕ := KS + 6

end CriticalCounting.Walks.Prop31.Final
