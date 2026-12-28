import CritFPTAS.SCPositiveBasic

/-!
# SC-POSITIVE node `[NL-CORE]` from its level-2 inputs (sorry-free)

Design report: `formalization/reports/SCPOSITIVE-design.md` §4–§5. Proves
`nl_core_proof : PosUDiagStmt d → PosF4Stmt d → PosNLChainStmt d → PosNLStepStmt d →
PosNLEarlyStmt d → PosNLLateStmt d → PosNLCoreStmt d`, i.e. (F10)(II) for `h ≤ 1` along Route B
(`ρ = τ = h^{2/3}`). Source (positive.md §5): "By the entropy chain rule for the random reveal
order, `log E_μe^{B−E_μB}=KL(μ‖ν) ≤ C∫_0^∞Σ_xρ_xEa_t(x)²dt`. Through time one … the cost is at most
`C(‖τ‖_2²+h^⊤U^τh)`. For `t≥1` … `≤ Ct^{-2}Σ_{ρ_y>0}h_y²/ρ_y`. … The last sum is `h^⊤U^τh`.
Integrating proves the first estimate. Choose `τ_x=h_x^{2/3}` and use (F1) to obtain the second."

Proved here: `centLogMGF_eq_kl` ([NL-ENT]: `log E_μe^{B−E_μB} = KL(μ‖ν)`, `ν = e^Bμ/E_μe^B`),
`revealP_nonneg`, the pointwise use of [NL-STEP] under the time integral, the split
`(0,∞) = (0,1] ∪ (1,∞)` (`lintegral_union_le`), and the exponent bookkeeping
`(h^{2/3})² = h^{4/3} = h²/h^{2/3}`.

Reused: `SCProb.kl`, `SCProb.tilt`, Mathlib `MeasureTheory.setLIntegral_mono'`,
`MeasureTheory.lintegral_const_mul'`, `MeasureTheory.lintegral_union_le`,
`Set.Ioc_union_Ioi_eq_Ioi`, `ENNReal.ofReal_le_ofReal_iff`, `ENNReal.ofReal_mul`,
`ENNReal.ofReal_add`, `Real.rpow_natCast`, `Real.rpow_mul`, `Real.rpow_sub`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCPositive

open Finset Walks Matrix MeasureTheory

section aux

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **[NL-ENT]** (positive.md §5): "`log E_μe^{B−E_μB}=KL(μ‖ν)`" for `ν = e^Bμ/E_μe^B`. -/
lemma centLogMGF_eq_kl (μ B : (V → Bool) → ℝ) (hμ : ∀ σ, 0 ≤ μ σ) (hμ1 : ∑ σ, μ σ = 1) :
    centLogMGF μ B = SCProb.kl μ (SCProb.tilt μ B) := by
  set Z := ∑ σ, μ σ * Real.exp (B σ) with hZ
  have hZpos : 0 < Z := by
    obtain ⟨σ, hσ⟩ : ∃ σ, 0 < μ σ := by
      by_contra hcon; push Not at hcon
      have : ∑ σ, μ σ = 0 := Finset.sum_eq_zero fun σ _ => le_antisymm (hcon σ) (hμ σ)
      linarith
    exact lt_of_lt_of_le (mul_pos hσ (Real.exp_pos _))
      (Finset.single_le_sum (fun σ _ => mul_nonneg (hμ σ) (Real.exp_pos _).le) (Finset.mem_univ σ))
  set E := expect μ B with hE
  have hL : centLogMGF μ B = Real.log Z - E := by
    unfold centLogMGF
    have : ∑ σ, μ σ * Real.exp (B σ - expect μ B) = Z / Real.exp E := by
      rw [hZ, Finset.sum_div]
      exact Finset.sum_congr rfl fun σ _ => by rw [Real.exp_sub, hE]; ring
    rw [this, Real.log_div hZpos.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hR : SCProb.kl μ (SCProb.tilt μ B) = Real.log Z - E := by
    unfold SCProb.kl SCProb.tilt
    have hpt : ∀ σ, μ σ * Real.log (μ σ / (μ σ * Real.exp (B σ) / Z)) =
        μ σ * (Real.log Z - B σ) := by
      intro σ
      rcases (hμ σ).eq_or_lt with h0 | hp
      · rw [← h0]; simp
      · have e : μ σ / (μ σ * Real.exp (B σ) / Z) = Z / Real.exp (B σ) := by
          field_simp
        rw [e, Real.log_div hZpos.ne' (Real.exp_pos _).ne', Real.log_exp]
    rw [Finset.sum_congr rfl fun σ _ => hpt σ]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hμ1, one_mul]
    rw [hE, expect]
  rw [hL, hR]

lemma revealP_nonneg {ρ : V → ℝ} (hρ : ∀ x, 0 ≤ ρ x) {t : ℝ} (ht : 0 ≤ t) (J : Finset V) :
    0 ≤ revealP ρ t J := by
  unfold revealP
  refine mul_nonneg (Finset.prod_nonneg fun x _ => (Real.exp_pos _).le)
    (Finset.prod_nonneg fun x _ => ?_)
  rw [sub_nonneg, Real.exp_le_one_iff]
  have := mul_nonneg (hρ x) ht
  linarith

end aux

/-- `(x^{2/3})² = x^{4/3}`. -/
lemma rpow23_sq {x : ℝ} (hx : 0 ≤ x) : (x ^ ((2 : ℝ) / 3)) ^ 2 = x ^ ((4 : ℝ) / 3) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

/-- `x²/x^{2/3} = x^{4/3}` (and `0` at `x = 0`). -/
lemma rpow23_div {x : ℝ} (hx : 0 ≤ x) :
    (if x ^ ((2 : ℝ) / 3) = 0 then 0 else x ^ 2 / x ^ ((2 : ℝ) / 3)) = x ^ ((4 : ℝ) / 3) := by
  rcases hx.eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  · have hne : x ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
    rw [if_neg hne, ← Real.rpow_natCast, ← Real.rpow_sub hpos]; norm_num

/-- **[NL-CORE] from its level-2 inputs** (positive.md §5, quoted in the module docstring).
`may_assume`: POS-U diagonal form (`PosUDiagStmt`), [F4], [NL-CHAIN], [NL-STEP], [NL-EARLY],
[NL-LATE]. -/
theorem nl_core_proof {d : ℕ} (hd : 2 ≤ d) (h_UD : PosUDiagStmt d) (h_F4 : PosF4Stmt d)
    (h_CH : PosNLChainStmt d) (h_ST : PosNLStepStmt d) (h_EA : PosNLEarlyStmt d)
    (h_LA : PosNLLateStmt d) : PosNLCoreStmt d := by
  obtain ⟨q, c, C₄, hq1, hq2, hc, hC₄, hF4⟩ :=
    h_F4 (pbarPos d) (pbarPos_nonneg hd) (pbarPos_lt_one hd)
  obtain ⟨Cs, hCs, HS⟩ := h_ST q c C₄ hq1 hq2 hc hC₄ hF4
  obtain ⟨Ce, hCe, HE⟩ := h_EA q c C₄ hq1 hq2 hc hC₄
  obtain ⟨Cl, hCl, HL⟩ := h_LA q c C₄ hq1 hq2 hc hC₄
  obtain ⟨Cd, hCd, HD⟩ := h_UD
  refine ⟨Cs * (Ce * (1 + Cd) + Cl), by positivity,
    fun V _ _ G _ hdeg lam hlam B h hh hB => ?_⟩
  have hlam0 : ∀ x, 0 ≤ lam x := fun x => (hlam x).1
  have hμ0 := hcMu_nonneg G hlam0
  have hμ1 := hcMu_sum_one G hlam0
  have hh0 : ∀ x, 0 ≤ h x := fun x => (hh x).1
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : V → ℝ, ρ = fun x => h x ^ ((2 : ℝ) / 3) := ⟨_, rfl⟩
  have hρ : ∀ x, 0 ≤ ρ x ∧ ρ x ≤ 1 := fun x => by
    rw [hρdef]
    exact ⟨Real.rpow_nonneg (hh0 x) _, Real.rpow_le_one (hh0 x) (hh x).2 (by norm_num)⟩
  have hρ0 : ∀ x, ρ x = 0 → h x = 0 := fun x hx => by
    rw [hρdef] at hx
    exact ((Real.rpow_eq_zero_iff_of_nonneg (hh0 x)).1 hx).1
  have hρpos : ∀ x, 0 < h x → 0 < ρ x := fun x hx => by
    rw [hρdef]; exact Real.rpow_pos_of_pos hx _
  -- [NL-ENT] and [NL-CHAIN]
  have hent := centLogMGF_eq_kl (SCProb.hcMu G lam) B hμ0 hμ1
  have hch := h_CH V G lam hlam0 B h ρ hh0 hB (fun x => (hρ x).1) hρpos
  -- [NL-STEP] under the integral
  have hpt : ∀ t ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal (klCondInt (SCProb.hcMu G lam) (SCProb.tilt (SCProb.hcMu G lam) B) ρ t) ≤
        ENNReal.ofReal (Cs * aInt G d q c C₄ h ρ t) := by
    intro t ht
    apply ENNReal.ofReal_le_ofReal
    unfold klCondInt aInt
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have hin : ∑ J ∈ univ.filter (fun J : Finset V => x ∈ J), revealP ρ t J *
        ∑ σ, SCProb.hcMu G lam σ * bernKL (condOcc (SCProb.hcMu G lam) J x σ)
          (condOcc (SCProb.tilt (SCProb.hcMu G lam) B) J x σ) ≤
        ∑ J ∈ univ.filter (fun J : Finset V => x ∈ J), revealP ρ t J *
          (Cs * aBound G d q c C₄ h J x ^ 2) := by
      refine Finset.sum_le_sum fun J hJ => ?_
      refine mul_le_mul_of_nonneg_left ?_ (revealP_nonneg (fun y => (hρ y).1) (le_of_lt ht) J)
      have hxJ : x ∈ J := (Finset.mem_filter.1 hJ).2
      calc ∑ σ, SCProb.hcMu G lam σ * bernKL (condOcc (SCProb.hcMu G lam) J x σ)
            (condOcc (SCProb.tilt (SCProb.hcMu G lam) B) J x σ)
          ≤ ∑ σ, SCProb.hcMu G lam σ * (Cs * aBound G d q c C₄ h J x ^ 2) := by
            refine Finset.sum_le_sum fun σ _ => ?_
            rcases (hμ0 σ).eq_or_lt with h0 | hp
            · rw [← h0]; simp
            · exact mul_le_mul_of_nonneg_left (HS V G hdeg lam hlam B h hh hB J x σ hxJ hp)
                (hμ0 σ)
        _ = Cs * aBound G d q c C₄ h J x ^ 2 := by rw [← Finset.sum_mul, hμ1, one_mul]
    calc ρ x * ∑ J ∈ univ.filter (fun J : Finset V => x ∈ J), revealP ρ t J *
          ∑ σ, SCProb.hcMu G lam σ * bernKL (condOcc (SCProb.hcMu G lam) J x σ)
            (condOcc (SCProb.tilt (SCProb.hcMu G lam) B) J x σ)
        ≤ ρ x * ∑ J ∈ univ.filter (fun J : Finset V => x ∈ J), revealP ρ t J *
            (Cs * aBound G d q c C₄ h J x ^ 2) := mul_le_mul_of_nonneg_left hin (hρ x).1
      _ = Cs * (ρ x * ∑ J ∈ univ.filter (fun J : Finset V => x ∈ J), revealP ρ t J *
            aBound G d q c C₄ h J x ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun J _ => by ring
  -- the time split
  have hint : ∫⁻ t in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (klCondInt (SCProb.hcMu G lam) (SCProb.tilt (SCProb.hcMu G lam) B) ρ t) ≤
      ENNReal.ofReal Cs * ((∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (aInt G d q c C₄ h ρ t)) +
        ∫⁻ t in Set.Ioi (1 : ℝ), ENNReal.ofReal (aInt G d q c C₄ h ρ t)) := by
    calc ∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (klCondInt (SCProb.hcMu G lam) (SCProb.tilt (SCProb.hcMu G lam) B) ρ t)
        ≤ ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Cs * aInt G d q c C₄ h ρ t) :=
          setLIntegral_mono' measurableSet_Ioi hpt
      _ = ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal Cs * ENNReal.ofReal (aInt G d q c C₄ h ρ t) := by
          refine lintegral_congr fun t => ?_
          rw [ENNReal.ofReal_mul hCs]
      _ = ENNReal.ofReal Cs * ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (aInt G d q c C₄ h ρ t) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal Cs * ((∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (aInt G d q c C₄ h ρ t)) +
            ∫⁻ t in Set.Ioi (1 : ℝ), ENNReal.ofReal (aInt G d q c C₄ h ρ t)) := by
          refine mul_le_mul' le_rfl ?_
          rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
          exact lintegral_union_le (μ := MeasureTheory.volume)
            (fun t => ENNReal.ofReal (aInt G d q c C₄ h ρ t)) (Set.Ioc (0 : ℝ) 1) (Set.Ioi 1)
  -- [NL-EARLY] (`τ = ρ`) and [NL-LATE]
  have he := HE V G hdeg h ρ hh hρ
  have hl := HL V G hdeg h ρ hh hρ hρ0
  set X := Ce * (∑ x, ρ x ^ 2 + ∑ x, ∑ y, h x * posU G d ρ x y * h y) with hX
  set Y := Cl * ∑ x, (if ρ x = 0 then 0 else h x ^ 2 / ρ x) with hY
  have hS : ∀ x, (if ρ x = 0 then 0 else h x ^ 2 / ρ x) = h x ^ ((4 : ℝ) / 3) := fun x => by
    rw [hρdef]; exact rpow23_div (hh0 x)
  have hρ2 : ∀ x, ρ x ^ 2 = h x ^ ((4 : ℝ) / 3) := fun x => by rw [hρdef]; exact rpow23_sq (hh0 x)
  have hsum0 : 0 ≤ ∑ x, h x ^ ((4 : ℝ) / 3) :=
    Finset.sum_nonneg fun x _ => Real.rpow_nonneg (hh0 x) _
  have hUD := HD V G hdeg ρ hρ h hρ0
  simp only [hS] at hUD
  have hY' : Y = Cl * ∑ x, h x ^ ((4 : ℝ) / 3) := by rw [hY]; simp only [hS]
  have hX' : X ≤ Ce * ((1 + Cd) * ∑ x, h x ^ ((4 : ℝ) / 3)) := by
    rw [hX]
    refine mul_le_mul_of_nonneg_left ?_ hCe
    simp only [hρ2]
    linarith
  have hQ0 : 0 ≤ ∑ x, ∑ y, h x * posU G d ρ x y * h y :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg (mul_nonneg (hh0 x) (posU_nonneg G d ρ x y)) (hh0 y)
  have hX0 : 0 ≤ X := by
    rw [hX]; exact mul_nonneg hCe (add_nonneg (Finset.sum_nonneg fun x _ => sq_nonneg _) hQ0)
  have hY0 : 0 ≤ Y := by rw [hY']; exact mul_nonneg hCl hsum0
  have htot : ENNReal.ofReal (SCProb.kl (SCProb.hcMu G lam) (SCProb.tilt (SCProb.hcMu G lam) B)) ≤
      ENNReal.ofReal (Cs * (X + Y)) := by
    refine hch.trans (hint.trans ?_)
    rw [ENNReal.ofReal_mul hCs, ENNReal.ofReal_add hX0 hY0]
    exact mul_le_mul' le_rfl (add_le_add he hl)
  have hkl := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 htot
  rw [hent]
  calc SCProb.kl (SCProb.hcMu G lam) (SCProb.tilt (SCProb.hcMu G lam) B) ≤ Cs * (X + Y) := hkl
    _ ≤ Cs * (Ce * ((1 + Cd) * ∑ x, h x ^ ((4 : ℝ) / 3)) + Cl * ∑ x, h x ^ ((4 : ℝ) / 3)) := by
        rw [hY']; exact mul_le_mul_of_nonneg_left (by linarith) hCs
    _ = Cs * (Ce * (1 + Cd) + Cl) * ∑ x, h x ^ ((4 : ℝ) / 3) := by ring

end CritFPTAS.SCPositive
