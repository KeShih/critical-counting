import CriticalCounting.Walks.Prop31.Final.Consts

/-!
# Walks Prop 3.1, lane L18 (Final): the smallness conditions from `β ≤ L^{-C_β}`, `α ≤ (β/L)^{C_α}`

Blueprint B4.4 ("Where the smallness of β, α enters", (1) `γ₀ ≤ c/(4b)`, (2) `γ² = C(β² + α²P) ≤ 1/P`).
With `C_β = max(C_β⁸, 3, k_γ + 1)` and `C_α = K_S + 6`, and `L` above explicit thresholds, every
smallness hypothesis of `oneWord_le_rhs` holds: `β ≤ 1/(8b)`, `β ≤ 1`, `β ≤ γ_m`, `β ≤ convG`,
`β ≤ γ`, `β ≤ L^{-C_β⁸}`, `(eq:car) ≤ γ²`, `e^{α√((d+2)S)} − 1 ≤ γ`, `α√S ≤ 1`, `2α√S ≤ β`, `α ≤ 1`.

## Main statement
**`small_all`**.
-/

noncomputable section

open Real

namespace CriticalCounting.Walks.Prop31.Final

open CriticalCounting.Walks.Prop31 CriticalCounting.Walks.Prop31.Moment
  CriticalCounting.HardCore.Walk CriticalCounting.Walks.Prop31.Wire9

variable {d : ℕ}

/-- `C_β = max(max C_β⁸ 3, k_γ + 1)`. -/
def Cβf (d : ℕ) (Cβ₈ : ℕ) : ℕ := max (max Cβ₈ 3) (kγ d + 1)

lemma pow_div_le {β L : ℝ} {C : ℕ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hL : 1 ≤ L) (hC : 1 ≤ C) :
    (β / L) ^ C ≤ β / L ^ C := by
  rw [div_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc β ^ C ≤ β ^ 1 := pow_le_pow_of_le_one hβ0 hβ1 hC
    _ = β := pow_one β

set_option maxHeartbeats 1000000 in
/-- **All smallness conditions.** -/
theorem small_all {V : Type} [Fintype V] (hd : 2 ≤ d) {Cβ₈ : ℕ} {γm : ℝ} (hγm : 0 < γm) {cS : ℝ}
    {KS : ℕ} (hcS : 1 ≤ cS) {L : ℝ} (hL2 : 2 + log ((Fintype.card V : ℝ) + 2) ≤ L)
    (hth1 : 8 * cbf d ≤ L) (hth2 : γm⁻¹ ≤ L) (hth3 : (convG d)⁻¹ ≤ L)
    (hth5 : (cCar1 d + 1) * cγ d hd ≤ L) (hth6 : 2 * ((d : ℝ) + 2) * cS ≤ L)
    (hth7 : cCar2 d * cR1 d * cS ≤ L) (hconvG : 0 < convG d)
    {β α : ℝ} (hβ0 : 0 < β) (hβ : β ≤ (L ^ Cβf d Cβ₈)⁻¹) (hα0 : 0 < α)
    (hα : α ≤ (β / L) ^ (KS + 6)) :
    β ≤ 1 / (8 * bf d L) ∧ β ≤ 1 ∧ β ≤ γm ∧ β ≤ convG d ∧ β ≤ γf d hd L (Fintype.card V) ∧
      β ≤ (L ^ Cβ₈)⁻¹ ∧
      Ctx'.carConst (V := V) (d := d) (α := α) β (2 * α * √(cS * L ^ KS))
          (R0f d (bf d L)) (cS * L ^ KS) ≤ γf d hd L (Fintype.card V) ^ 2 ∧
      Real.exp (α * √(((d : ℝ) + 2) * (cS * L ^ KS))) - 1 ≤ γf d hd L (Fintype.card V) ∧
      α * √(cS * L ^ KS) ≤ 1 ∧ 2 * α * √(cS * L ^ KS) ≤ β ∧ α ≤ 1 := by
  have hL : 1 ≤ L := by linarith [Geom.two_le_L hL2]
  have hn : log ((Fintype.card V : ℝ) + 2) ≤ L := by linarith
  have hcb := one_le_cbf (d := d)
  have hCβ1 : 2 + 1 ≤ Cβf d Cβ₈ := le_trans (le_trans (by norm_num) (le_max_right _ _))
    (le_max_left _ _)
  have hCβ2 : kγ d + 1 ≤ Cβf d Cβ₈ := le_max_right _ _
  have hCβ3 : 0 + 1 ≤ Cβf d Cβ₈ := by omega
  have hCβ4 : Cβ₈ ≤ Cβf d Cβ₈ := le_trans (le_max_left _ _) (le_max_left _ _)
  -- (a), (b)
  have ha := le_inv_of_pow hL (by positivity : 0 < 8 * cbf d) hth1 hCβ1 hβ
  have hb := bf_PB' (d := d) hL
  unfold PB at hb
  have hb1 := one_le_bf (d := d) L
  have h8b : β ≤ 1 / (8 * bf d L) := by
    refine ha.trans ?_
    rw [one_div]
    exact inv_anti₀ (by positivity) (by nlinarith)
  have hβ1 : β ≤ 1 := h8b.trans (by rw [div_le_one (by positivity)]; linarith)
  -- (c), (d)
  have hc := le_inv_of_pow hL (inv_pos.2 hγm) hth2 hCβ3 hβ
  rw [pow_zero, mul_one, inv_inv] at hc
  have hd' := le_inv_of_pow hL (inv_pos.2 hconvG) hth3 hCβ3 hβ
  rw [pow_zero, mul_one, inv_inv] at hd'
  -- (e)
  have hcγ := cγ_pos hd
  have hc1 : 0 < cCar1 d + 1 := by unfold cCar1; positivity
  have he := le_inv_of_pow hL (by positivity) hth5 hCβ2 hβ
  have hγ := γf_ge hd hL (n := Fintype.card V) hn
  have hγpos : 0 < (cγ d hd * L ^ kγ d)⁻¹ := by positivity
  have hβγ' : (cCar1 d + 1) * β ≤ γf d hd L (Fintype.card V) := by
    have : ((cCar1 d + 1) * cγ d hd * L ^ kγ d)⁻¹ * (cCar1 d + 1) = (cγ d hd * L ^ kγ d)⁻¹ := by
      field_simp
    calc (cCar1 d + 1) * β ≤ (cCar1 d + 1) * ((cCar1 d + 1) * cγ d hd * L ^ kγ d)⁻¹ :=
          mul_le_mul_of_nonneg_left he hc1.le
      _ = (cγ d hd * L ^ kγ d)⁻¹ := by rw [mul_comm]; exact this
      _ ≤ _ := hγ
  have hβγ : β ≤ γf d hd L (Fintype.card V) := by
    have : β ≤ (cCar1 d + 1) * β := le_mul_of_one_le_left hβ0.le (by unfold cCar1; nlinarith [show (0:ℝ) ≤ d from Nat.cast_nonneg d])
    linarith
  -- (f)
  have hf : β ≤ (L ^ Cβ₈)⁻¹ := hβ.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hL hCβ4))
  -- α
  set S := cS * L ^ KS with hSdef
  have hS1 : 1 ≤ S := by have := one_le_pow₀ (n := KS) hL; nlinarith
  have hαβ : α ≤ β / L ^ (KS + 6) := hα.trans (pow_div_le hβ0.le hβ1 hL (by omega))
  have hLK : 0 < L ^ (KS + 6) := by positivity
  have hαS : α * S ≤ β * cS / L ^ 6 := by
    have e : β / L ^ (KS + 6) * S = β * cS / L ^ 6 := by
      rw [hSdef, pow_add]; field_simp
    calc α * S ≤ β / L ^ (KS + 6) * S := mul_le_mul_of_nonneg_right hαβ (by linarith)
      _ = _ := e
  have hL6 : L ≤ L ^ 6 := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ 6 := pow_le_pow_right₀ hL (by norm_num)
  have hd2 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hcS6 : 2 * ((d : ℝ) + 2) * cS ≤ L ^ 6 := hth6.trans hL6
  have hβcS : β * cS / L ^ 6 * (2 * ((d : ℝ) + 2)) ≤ β := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hsqrtS : √S ≤ S := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have h2cS : 2 * cS ≤ L ^ 6 := le_trans (by nlinarith) hcS6
  have hL6pos : 0 < L ^ 6 := by positivity
  have hβcS2 : 2 * (β * cS / L ^ 6) ≤ β := by
    rw [mul_div_assoc', div_le_iff₀ hL6pos]
    have := mul_le_mul_of_nonneg_left h2cS hβ0.le
    linarith
  have hα2S : 2 * α * √S ≤ β := by
    have h1 : α * √S ≤ α * S := mul_le_mul_of_nonneg_left hsqrtS hα0.le
    linarith
  have hα1S : α * √S ≤ 1 := by linarith
  have hα1 : α ≤ 1 := by
    have : α ≤ α * √S := le_mul_of_one_le_right hα0.le (by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith)
    linarith
  -- (j)
  have hy0 : 0 ≤ α * √(((d : ℝ) + 2) * S) := by positivity
  have hy : α * √(((d : ℝ) + 2) * S) ≤ β / 2 := by
    have hs : √(((d : ℝ) + 2) * S) ≤ ((d : ℝ) + 2) * S := by
      have hx1 : (1 : ℝ) ≤ ((d : ℝ) + 2) * S := by nlinarith
      rw [Real.sqrt_le_left (by positivity)]
      exact le_self_pow₀ hx1 (by norm_num)
    have h1 : α * √(((d : ℝ) + 2) * S) ≤ ((d : ℝ) + 2) * (α * S) := by
      calc α * √(((d : ℝ) + 2) * S) ≤ α * (((d : ℝ) + 2) * S) :=
            mul_le_mul_of_nonneg_left hs hα0.le
        _ = _ := by ring
    have h2 : ((d : ℝ) + 2) * (α * S) ≤ ((d : ℝ) + 2) * (β * cS / L ^ 6) :=
      mul_le_mul_of_nonneg_left hαS (by positivity)
    have h3 : ((d : ℝ) + 2) * (β * cS / L ^ 6) ≤ β / 2 := by
      have := hβcS
      have e : β * cS / L ^ 6 * (2 * ((d : ℝ) + 2)) = 2 * (((d : ℝ) + 2) * (β * cS / L ^ 6)) := by
        ring
      linarith
    linarith
  have hexp : Real.exp (α * √(((d : ℝ) + 2) * S)) - 1 ≤ γf d hd L (Fintype.card V) := by
    have hy1 : |α * √(((d : ℝ) + 2) * S)| ≤ 1 := by rw [abs_of_nonneg hy0]; linarith
    have h := Real.abs_exp_sub_one_le hy1
    rw [abs_of_nonneg hy0] at h
    have := le_abs_self (Real.exp (α * √(((d : ℝ) + 2) * S)) - 1)
    linarith
  -- (k)
  have hcar := carConst_le (V := V) (d := d) hL2 (α := α) (β := β)
    (R₀ := (R0f d (bf d L) : ℝ)) (by linarith : 0 ≤ S) (Nat.cast_nonneg _)
  have hR1 := R1_PB (d := d) hd hL
  unfold PB at hR1
  have hcR : 0 ≤ cR1 d := by
    by_contra h; push Not at h
    have : cR1 d * L ^ 4 < 0 := mul_neg_of_neg_of_pos h (by positivity)
    have : (0 : ℝ) ≤ (R0f d (bf d L) : ℝ) + 1 := by positivity
    unfold cR1 at *; linarith
  have hcc2 : 0 ≤ cCar2 d := by unfold cCar2; have := (Geom.bubbleConst_pos d).le; positivity
  have hα2 : α ^ 2 ≤ (β * cS / L ^ 6) ^ 2 / S ^ 2 := by
    rw [le_div_iff₀ (by positivity), ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hαS 2
  have hsmallα : cCar2 d * α ^ 2 * ((R0f d (bf d L) : ℝ) + 1) * L * S ≤ β ^ 2 := by
    have hRL : ((R0f d (bf d L) : ℝ) + 1) * L * S ≤ cR1 d * L ^ 5 * S := by
      have : ((R0f d (bf d L) : ℝ) + 1) * L ≤ cR1 d * L ^ 4 * L :=
        mul_le_mul_of_nonneg_right hR1 (by linarith)
      calc ((R0f d (bf d L) : ℝ) + 1) * L * S ≤ cR1 d * L ^ 4 * L * S :=
            mul_le_mul_of_nonneg_right this (by linarith)
        _ = cR1 d * L ^ 5 * S := by ring
    have hstep : cCar2 d * α ^ 2 * (((R0f d (bf d L) : ℝ) + 1) * L * S) ≤
        cCar2 d * ((β * cS / L ^ 6) ^ 2 / S ^ 2) * (cR1 d * L ^ 5 * S) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hα2 hcc2) hRL (by positivity)
        (mul_nonneg hcc2 (by positivity))
    have e : cCar2 d * ((β * cS / L ^ 6) ^ 2 / S ^ 2) * (cR1 d * L ^ 5 * S) =
        β ^ 2 * (cCar2 d * cR1 d * cS) * (cS / (L ^ 7 * S)) := by
      field_simp
    have hcSS : cS / (L ^ 7 * S) ≤ 1 / L := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have h7 : L ≤ L ^ 7 := by
        calc L = L ^ 1 := (pow_one L).symm
          _ ≤ L ^ 7 := pow_le_pow_right₀ hL (by norm_num)
      have hcSS' : cS ≤ S := by
        rw [hSdef]; exact le_mul_of_one_le_right (by linarith) (one_le_pow₀ hL)
      calc cS * L ≤ S * L ^ 7 := mul_le_mul hcSS' h7 (by linarith) (by linarith)
        _ = L ^ 7 * S := by ring
    have hfin : β ^ 2 * (cCar2 d * cR1 d * cS) * (cS / (L ^ 7 * S)) ≤ β ^ 2 := by
      have h1 : (cCar2 d * cR1 d * cS) * (cS / (L ^ 7 * S)) ≤ 1 := by
        calc (cCar2 d * cR1 d * cS) * (cS / (L ^ 7 * S)) ≤ L * (1 / L) :=
              mul_le_mul hth7 hcSS (by positivity) (by linarith)
          _ = 1 := by field_simp
      have := mul_le_mul_of_nonneg_left h1 (sq_nonneg β)
      nlinarith
    calc cCar2 d * α ^ 2 * ((R0f d (bf d L) : ℝ) + 1) * L * S
        = cCar2 d * α ^ 2 * (((R0f d (bf d L) : ℝ) + 1) * L * S) := by ring
      _ ≤ _ := hstep
      _ = _ := e
      _ ≤ _ := hfin
  have hcar2 : Ctx'.carConst (V := V) (d := d) (α := α) β (2 * α * √S) (R0f d (bf d L)) S ≤
      γf d hd L (Fintype.card V) ^ 2 := by
    refine hcar.trans ?_
    have h1 : cCar1 d * β ^ 2 + cCar2 d * α ^ 2 * ((R0f d (bf d L) : ℝ) + 1) * L * S ≤
        (cCar1 d + 1) * β ^ 2 := by linarith [hsmallα]
    have h2 : (cCar1 d + 1) * β ^ 2 ≤ ((cCar1 d + 1) * β) ^ 2 := by
      have h1c : 1 ≤ cCar1 d + 1 := by
        have : 0 ≤ cCar1 d := by unfold cCar1; positivity
        linarith
      have := mul_le_mul_of_nonneg_right (le_self_pow₀ h1c (by norm_num : (2 : ℕ) ≠ 0))
        (sq_nonneg β)
      rw [mul_pow]; exact this
    have h3 : ((cCar1 d + 1) * β) ^ 2 ≤ γf d hd L (Fintype.card V) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hβγ' 2
    linarith
  exact ⟨h8b, hβ1, hc, hd', hβγ, hf, hcar2, hexp, hα1S, hα2S, hα1⟩

end CriticalCounting.Walks.Prop31.Final
