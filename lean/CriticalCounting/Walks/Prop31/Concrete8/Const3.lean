import CriticalCounting.Walks.Prop31.Concrete8.Const2

/-!
# Concrete8/Const3: Lemma 8.1's constant `P₈` and the choice of parameters (B3 S8.27, end)

Lane L15. Blueprint B3 S8.27, conclusion:

> `Σ_j ‖U_j u‖²/(h_j+δ) ≤ (1 + 18 C'_{(2)} a^{-1} e⁴ P) ‖u‖²` … using `a^{-2σ₁} ≤ a^{-1}` and
> `h^{2σ₁}/(h+δ) ≤ δ^{-4/P₁} = e^{4L²/(L²+8)} ≤ e⁴`.

## Statements
* `K0_le`: the number of Lemma 5.2 pieces `K₀ = 1 + partCoeff·Ppart(1, L)·L⁴·ε₀^{-3} ≤ c_K L^{37}`
  (L3's count for `ε₀ = Θ₀ κ_a L^{-8}`).
* `p8_le`: L8's constant `P8C … ≤ C₈ L^{48}` (`c₂(σ₁)^{-1} ≲ L²`, `a^{-1} ≲ L⁸`, `δ^{2σ₁−1} ≤ e⁴`,
  `2b+1 ≤ 7L`, `K₀ ≲ L^{37}`).
* **`small81_of_L`** (the target of this file): there are `L₀ ≥ 1`, `C₈`, `C_β = 5`, `K₈ = 48` such
  that for every `L ≥ L₀`, `n + 2 ≤ e^L`, `0 < β ≤ L^{-5}`, `0 ≤ γ_J ≤ β` there are parameters
  `a, ε₀ ∈ (0,1], γ, γ₁, γ₂, σ₁` with `Small81 d hd n n β γ_J a ε₀ ((n+1)e^{-L⁴}) e^{-L²} γ γ₁ γ₂ σ₁`
  and `P8C d hd β a e^{-L²} σ₁ ⌈2L⌉₊ K₀ ≤ C₈ L^{48}` (`K₀` with this `ε₀`).

## Deviations
`L₀ = 3 + Σ_i |T_i|` over the eleven explicit thresholds of `small81_main`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Real

namespace CriticalCounting.Walks.Prop31.Concrete8

open CriticalCounting Sec8 Transport

variable {d : ℕ}

/-- The coefficient of the piece count. -/
def cKC (d : ℕ) (hd : 2 ≤ d) : ℝ :=
  1 + Geom.partCoeff d * (4 * Geom.pathConst d + 25 * Geom.distConst d) /
    (κaC d hd * θ0C d hd) ^ 3

/-- The constant of `P₈ ≤ C₈ L^{48}`. -/
def C8C (d : ℕ) (hd : 2 ≤ d) : ℝ :=
  1 + 2 * 16 * (32 * C2x d hd * (9 / m0C d)) * (1 / κaC d hd) * exp 4 *
    (3 * CE d (Holo.CFst d hd) ^ 2 * 7 * cKC d hd)

lemma partCoeff_nonneg (d : ℕ) : 0 ≤ Geom.partCoeff d := by
  unfold Geom.partCoeff
  have := Geom.bubbleConst_pos d; have := Geom.ptConst_pos d
  positivity

lemma distConst_nonneg (d : ℕ) : 0 ≤ Geom.distConst d := by
  unfold Geom.distConst
  have := Geom.pathConst_pos d
  have : 0 ≤ CriticalCounting.HardCore.Walk.PreSlot.lagLoss d := by
    unfold CriticalCounting.HardCore.Walk.PreSlot.lagLoss; positivity
  positivity

lemma cKC_pos (hd : 2 ≤ d) : 0 < cKC d hd := by
  unfold cKC
  have := partCoeff_nonneg d; have := distConst_nonneg d; have := Geom.pathConst_pos d
  have := κaC_pos hd; have := θ0C_pos hd
  positivity

/-- **The piece count**: `K₀ ≤ c_K L^{37}`. -/
lemma K0_le (hd : 2 ≤ d) {L : ℝ} (hL1 : 1 ≤ L) :
    1 + Geom.partCoeff d * Geom.Ppart d 1 L * L ^ 4 * ((ε0C d hd L)⁻¹) ^ 3 ≤ cKC d hd * L ^ 37 := by
  have hL0 : 0 < L := by linarith
  have hpc := partCoeff_nonneg d
  have hdC := distConst_nonneg d
  have hpC := Geom.pathConst_pos d
  have hκa := κaC_pos hd
  have hθ := θ0C_pos hd
  have hPp : Geom.Ppart d 1 L ≤ (4 * Geom.pathConst d + 25 * Geom.distConst d) * L ^ 9 := by
    unfold Geom.Ppart Geom.P1 Geom.P2
    have h59 : L ^ 5 ≤ L ^ 9 := pow_le_pow_right₀ hL1 (by norm_num)
    have := mul_le_mul_of_nonneg_left h59 hpC.le
    have e : (4 * Geom.pathConst d + 25 * Geom.distConst d) * L ^ 9 =
        4 * (Geom.pathConst d * L ^ 9) + 25 * Geom.distConst d * L ^ 9 := by ring
    have e2 : Geom.pathConst d * (1 + 3) * L ^ 5 + Geom.distConst d * (1 + 4) ^ 2 * L ^ 9 =
        4 * (Geom.pathConst d * L ^ 5) + 25 * Geom.distConst d * L ^ 9 := by ring
    rw [e, e2]; linarith
  have hε : ((ε0C d hd L)⁻¹) ^ 3 = L ^ 24 / (κaC d hd * θ0C d hd) ^ 3 := by
    unfold ε0C aC; field_simp
  rw [hε]
  have hX : 0 ≤ L ^ 4 * (L ^ 24 / (κaC d hd * θ0C d hd) ^ 3) := by positivity
  have h1 : Geom.partCoeff d * Geom.Ppart d 1 L * L ^ 4 * (L ^ 24 / (κaC d hd * θ0C d hd) ^ 3) ≤
      Geom.partCoeff d * ((4 * Geom.pathConst d + 25 * Geom.distConst d) * L ^ 9) * L ^ 4 *
        (L ^ 24 / (κaC d hd * θ0C d hd) ^ 3) := by
    have := mul_le_mul_of_nonneg_left hPp hpc
    have := mul_le_mul_of_nonneg_right this hX
    simpa only [mul_assoc] using this
  have e3 : Geom.partCoeff d * ((4 * Geom.pathConst d + 25 * Geom.distConst d) * L ^ 9) * L ^ 4 *
      (L ^ 24 / (κaC d hd * θ0C d hd) ^ 3) =
      (Geom.partCoeff d * (4 * Geom.pathConst d + 25 * Geom.distConst d) /
        (κaC d hd * θ0C d hd) ^ 3) * L ^ 37 := by
    field_simp
  have h37 : 1 ≤ L ^ 37 := one_le_pow₀ hL1
  have e4 : cKC d hd * L ^ 37 = L ^ 37 + (Geom.partCoeff d * (4 * Geom.pathConst d +
      25 * Geom.distConst d) / (κaC d hd * θ0C d hd) ^ 3) * L ^ 37 := by
    unfold cKC; ring
  rw [e4]
  linarith

/-- **L8's constant `P₈` is polynomial**: `P8C … ≤ C₈ L^{48}`. -/
theorem p8_le (hd : 2 ≤ d) {L β : ℝ} (hL1 : 1 ≤ L) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    P8C d hd β (aC d hd L) (exp (-(L ^ 2))) (σ1C L) (Geom.b0 L)
      (1 + Geom.partCoeff d * Geom.Ppart d 1 L * L ^ 4 * ((ε0C d hd L)⁻¹) ^ 3) ≤
        C8C d hd * L ^ 48 := by
  have hL0 : 0 < L := by linarith
  set K := 1 + Geom.partCoeff d * Geom.Ppart d 1 L * L ^ 4 * ((ε0C d hd L)⁻¹) ^ 3 with hKdef
  have hK := K0_le hd hL1
  rw [← hKdef] at hK
  have hK0 : 0 ≤ K := by
    have := partCoeff_nonneg d
    have hPp : 0 ≤ Geom.Ppart d 1 L := by
      unfold Geom.Ppart Geom.P1 Geom.P2
      have := Geom.pathConst_pos d; have := distConst_nonneg d
      positivity
    have : 0 ≤ ((ε0C d hd L)⁻¹) ^ 3 := by
      unfold ε0C aC; have := κaC_pos hd; have := θ0C_pos hd; positivity
    rw [hKdef]; positivity
  have hcK := cKC_pos hd
  have hm := m0C_pos hd
  have hκa := κaC_pos hd
  have hCE := one_le_CE hd (Holo.CFst d hd)
  have hC2 : 1 ≤ max (C2S d) (Holo.CSec d hd) := (one_le_C2S hd).trans (le_max_left _ _)
  -- factor bounds
  have hF1 : (2 + 2 * β) ^ 2 ≤ 16 := by nlinarith
  have hc := c2S_ge hd hL1
  have hc0 : 0 < c2S d (σ1C L) := lt_of_lt_of_le (by positivity) hc
  have hF2 : 32 * max (C2S d) (Holo.CSec d hd) / c2S d (σ1C L) ≤
      32 * C2x d hd * (9 / m0C d) * L ^ 2 := by
    have h1 : 1 / c2S d (σ1C L) ≤ 1 / (m0C d / (9 * L ^ 2)) :=
      one_div_le_one_div_of_le (by positivity) hc
    have e : 32 * max (C2S d) (Holo.CSec d hd) / c2S d (σ1C L) =
        32 * max (C2S d) (Holo.CSec d hd) * (1 / c2S d (σ1C L)) := by ring
    have e2 : 32 * C2x d hd * (9 / m0C d) * L ^ 2 =
        32 * max (C2S d) (Holo.CSec d hd) * (1 / (m0C d / (9 * L ^ 2))) := by
      unfold C2x; field_simp
    rw [e, e2]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hF2' : 0 ≤ 32 * max (C2S d) (Holo.CSec d hd) / c2S d (σ1C L) := by positivity
  have hF3 : (aC d hd L)⁻¹ = (1 / κaC d hd) * L ^ 8 := by
    unfold aC; field_simp
  have hF4 := delta_pow_le L
  have hF4' : 0 ≤ exp (-(L ^ 2)) ^ (2 * σ1C L - 1) := Real.rpow_nonneg (exp_pos _).le _
  have hb : 2 * ((Geom.b0 L : ℕ) : ℝ) + 1 ≤ 7 * L := by
    have := Geom.b0_le hL0.le; linarith
  have hF5 : 3 * CE d (Holo.CFst d hd) ^ 2 * (2 * ((Geom.b0 L : ℕ) : ℝ) + 1) * K ≤
      3 * CE d (Holo.CFst d hd) ^ 2 * 7 * cKC d hd * L ^ 38 := by
    have h1 : (2 * ((Geom.b0 L : ℕ) : ℝ) + 1) * K ≤ (7 * L) * (cKC d hd * L ^ 37) :=
      mul_le_mul hb hK hK0 (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 3 * CE d (Holo.CFst d hd) ^ 2)
    have e : 3 * CE d (Holo.CFst d hd) ^ 2 * 7 * cKC d hd * L ^ 38 =
        3 * CE d (Holo.CFst d hd) ^ 2 * ((7 * L) * (cKC d hd * L ^ 37)) := by ring
    rw [e]
    simpa only [mul_assoc] using h2
  have hF5' : 0 ≤ 3 * CE d (Holo.CFst d hd) ^ 2 * (2 * ((Geom.b0 L : ℕ) : ℝ) + 1) * K := by
    positivity
  -- the product
  unfold P8C
  rw [hF3]
  have hB2 : 0 ≤ 32 * C2x d hd * (9 / m0C d) * L ^ 2 := by
    have : 0 < C2x d hd := by have := one_le_C2x hd; linarith
    positivity
  have p1 : 2 * (2 + 2 * β) ^ 2 ≤ 2 * 16 := by linarith
  have p2 : 2 * (2 + 2 * β) ^ 2 * (32 * max (C2S d) (Holo.CSec d hd) / c2S d (σ1C L)) ≤
      2 * 16 * (32 * C2x d hd * (9 / m0C d) * L ^ 2) :=
    mul_le_mul p1 hF2 hF2' (by norm_num)
  have p3 : 2 * (2 + 2 * β) ^ 2 * (32 * max (C2S d) (Holo.CSec d hd) / c2S d (σ1C L)) *
      ((1 / κaC d hd) * L ^ 8) ≤
      2 * 16 * (32 * C2x d hd * (9 / m0C d) * L ^ 2) * ((1 / κaC d hd) * L ^ 8) :=
    mul_le_mul_of_nonneg_right p2 (by positivity)
  have p4 : 2 * (2 + 2 * β) ^ 2 * (32 * max (C2S d) (Holo.CSec d hd) / c2S d (σ1C L)) *
      ((1 / κaC d hd) * L ^ 8) * exp (-(L ^ 2)) ^ (2 * σ1C L - 1) ≤
      2 * 16 * (32 * C2x d hd * (9 / m0C d) * L ^ 2) * ((1 / κaC d hd) * L ^ 8) * exp 4 :=
    mul_le_mul p3 hF4 hF4' (by positivity)
  have p5 := mul_le_mul p4 hF5 hF5' (by positivity)
  have e : 2 * 16 * (32 * C2x d hd * (9 / m0C d) * L ^ 2) * ((1 / κaC d hd) * L ^ 8) * exp 4 *
      (3 * CE d (Holo.CFst d hd) ^ 2 * 7 * cKC d hd * L ^ 38) = (C8C d hd - 1) * L ^ 48 := by
    unfold C8C; ring
  rw [e] at p5
  have h48 : 1 ≤ L ^ 48 := one_le_pow₀ hL1
  have : C8C d hd * L ^ 48 = L ^ 48 + (C8C d hd - 1) * L ^ 48 := by ring
  rw [this]
  linarith

/-- The threshold `L₀` (sum of the eleven explicit thresholds of `small81_main`). -/
def L0C (d : ℕ) (hd : 2 ≤ d) : ℝ :=
  3 + |48 * 10 ^ 7 * gC d ^ 2 * CCx d hd ^ 7 / cCh d ^ 3| + |4 * gC d / Holo.rCh d| +
    |48 * 10 ^ 7 * g1C d ^ 2 * C1x d hd ^ 7 / c1F d ^ 3| + |4 * g1C d / Holo.rF d hd| +
    |8 / rB d| + |4 * κ2C d hd / Holo.rS2 d hd| + |2 * A2C d / κ2C d hd| +
    |4 * (3 * d + 1) * (2 + 4 * (d : ℝ) ^ 2) / κ2C d hd ^ 2| + |120 / κaC d hd| + |κaC d hd| +
    |32 * CprCh d (Holo.Cch d hd)|

/-- **The smallness parameters of Lemma 8.1 as functions of `L`** (B3 S8.27). -/
theorem small81_of_L (hd : 2 ≤ d) : ∃ (L₀ C8 : ℝ) (Cβ K8 : ℕ), 1 ≤ L₀ ∧ ∀ (L : ℝ), L₀ ≤ L →
    ∀ (n : ℕ), (n : ℝ) + 2 ≤ Real.exp L →
    ∀ (β γJ : ℝ), 0 < β → β ≤ (L ^ Cβ)⁻¹ → 0 ≤ γJ → γJ ≤ β →
    ∃ (a ε0 γ γ1 γ2 σ1 : ℝ), 0 < ε0 ∧ ε0 ≤ 1 ∧
      Small81 d hd n n β γJ a ε0 (((n : ℝ) + 1) * Real.exp (-(1 * L ^ 4))) (Real.exp (-(L ^ 2)))
        γ γ1 γ2 σ1 ∧
      P8C d hd β a (Real.exp (-(L ^ 2))) σ1 (Geom.b0 L)
        (1 + Geom.partCoeff d * Geom.Ppart d 1 L * L ^ 4 * (ε0⁻¹) ^ 3) ≤ C8 * L ^ K8 := by
  refine ⟨L0C d hd, C8C d hd, 5, 48, ?_, fun L hL n hn β γJ hβ hβL hγJ0 hγJ => ?_⟩
  · unfold L0C
    have := abs_nonneg (48 * 10 ^ 7 * gC d ^ 2 * CCx d hd ^ 7 / cCh d ^ 3)
    have := abs_nonneg (4 * gC d / Holo.rCh d)
    have := abs_nonneg (48 * 10 ^ 7 * g1C d ^ 2 * C1x d hd ^ 7 / c1F d ^ 3)
    have := abs_nonneg (4 * g1C d / Holo.rF d hd)
    have := abs_nonneg (8 / rB d)
    have := abs_nonneg (4 * κ2C d hd / Holo.rS2 d hd)
    have := abs_nonneg (2 * A2C d / κ2C d hd)
    have := abs_nonneg (4 * (3 * d + 1) * (2 + 4 * (d : ℝ) ^ 2) / κ2C d hd ^ 2)
    have := abs_nonneg (120 / κaC d hd)
    have := abs_nonneg (κaC d hd)
    have := abs_nonneg (32 * CprCh d (Holo.Cch d hd))
    linarith
  unfold L0C at hL
  have a1 := abs_nonneg (48 * 10 ^ 7 * gC d ^ 2 * CCx d hd ^ 7 / cCh d ^ 3)
  have a2 := abs_nonneg (4 * gC d / Holo.rCh d)
  have a3 := abs_nonneg (48 * 10 ^ 7 * g1C d ^ 2 * C1x d hd ^ 7 / c1F d ^ 3)
  have a4 := abs_nonneg (4 * g1C d / Holo.rF d hd)
  have a5 := abs_nonneg (8 / rB d)
  have a6 := abs_nonneg (4 * κ2C d hd / Holo.rS2 d hd)
  have a7 := abs_nonneg (2 * A2C d / κ2C d hd)
  have a8 := abs_nonneg (4 * (3 * d + 1) * (2 + 4 * (d : ℝ) ^ 2) / κ2C d hd ^ 2)
  have a9 := abs_nonneg (120 / κaC d hd)
  have a10 := abs_nonneg (κaC d hd)
  have a11 := abs_nonneg (32 * CprCh d (Holo.Cch d hd))
  have b1 := le_abs_self (48 * 10 ^ 7 * gC d ^ 2 * CCx d hd ^ 7 / cCh d ^ 3)
  have b2 := le_abs_self (4 * gC d / Holo.rCh d)
  have b3 := le_abs_self (48 * 10 ^ 7 * g1C d ^ 2 * C1x d hd ^ 7 / c1F d ^ 3)
  have b4 := le_abs_self (4 * g1C d / Holo.rF d hd)
  have b5 := le_abs_self (8 / rB d)
  have b6 := le_abs_self (4 * κ2C d hd / Holo.rS2 d hd)
  have b7 := le_abs_self (2 * A2C d / κ2C d hd)
  have b8 := le_abs_self (4 * (3 * d + 1) * (2 + 4 * (d : ℝ) ^ 2) / κ2C d hd ^ 2)
  have b9 := le_abs_self (120 / κaC d hd)
  have b10 := le_abs_self (κaC d hd)
  have b11 := le_abs_self (32 * CprCh d (Holo.Cch d hd))
  have hL3 : 3 ≤ L := by linarith
  have hS := small81_main hd hL3 hn hβ hβL hγJ0 hγJ (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)
  have hθ := θ0C_pos hd
  have hθ4 := θ0C_le hd
  have ha : 0 < aC d hd L := hS.a0
  refine ⟨aC d hd L, ε0C d hd L, gC d * β, g1C d * β, γ2C d hd L, σ1C L, ?_, ?_, hS, ?_⟩
  · unfold ε0C; positivity
  · unfold ε0C
    have := mul_le_mul_of_nonneg_left hθ4 ha.le
    have := hS.a1
    linarith
  · obtain ⟨-, -, -, hβ1, -⟩ := beta_facts (by linarith) hβ hβL
    exact p8_le hd (by linarith) hβ.le hβ1

end CriticalCounting.Walks.Prop31.Concrete8
