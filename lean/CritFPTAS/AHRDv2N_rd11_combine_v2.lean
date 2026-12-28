import CritFPTAS.AHRDv2N_fold_hyps
import CritFPTAS.AHRDv2N_rd11_core_at
import CritFPTAS.ahm2bFinal

/-!
# ahm2v2 node `rd11_combine_v2` (RD11v2): clipping, Hölder, Fourier extraction, and the η-integration

Frozen statement: `AHRDv2Nodes.lean` (`CritFPTAS.AH.rd11_combine_v2`); design report
`formalization/reports/AHM2V2-design.md` §6.  `may_assume`: FOLD, FOLD-D, RD11-AT — all proved; the proved
node files `AHRDv2N_fold_hyps` (with `AHRDv2N_fold_Db`) and `AHRDv2N_rd11_core_at` are imported.  Root
theorems used: `AH.rd_transport`, `AH.revLab_law`, `AH.clip_wsum`, `AH.clip_mix` (`ahm2bFinal`).

Proof: the proof of the v1 node `N.rd11_combine` (`ahm2bN_rd11_combine.lean:2297–2550`) **copied**, with:
(1) the model is the fold `𝓜₂.fold` with `RDHyps` from FOLD (constants `foldK d K`, which keep every
constant read here: `CQs`, the radii, `ru`); (2) per hidden datum `η`, RD11-AT with `AS0 := AS η`,
`AD0 := √(AD η)` (FOLD-D turns the fold's `Db` into `Db2`); (3) the integrable majorant is
`c_* e^{C_W L}(S₀ (AS + AD + 2 + 2X₄) + 2δ₁)`, `S₀ = s_Q(e^{−b(p₀−p₁)/p₁} + e^{−b'} + 2^{−(M+1)})`, by the weighted
AM–GM `rd11v2_young` (`Real.geom_mean_le_arith_mean3_weighted`, exponent budget `1/p₁ + 1/(2a) ≤ 1/2`) and
`X² ≤ X₄` (`rd11v2_cs`, Cauchy–Schwarz on the sub-probability table law); (4) the budget: `S₀ ≤ 3e^{(C_Qs−E_t)L}`
by the v1 `rd11_K0_le` at `C_S = C_D = 0`, `E_t = |C_S| + |C_D| + E₁ + 2`, and the v1 `rd11_final_arith`.
-/

namespace CritFPTAS.AH.N2

open Finset MeasureTheory CritFPTAS.AH.N

/-- Weighted AM–GM: `z x^α y^β ≤ x + y + z²` for `x, y ≥ 0`, `z ≥ 1`, `α, β ≥ 0`, `α + β ≤ 1/2`. -/
theorem rd11v2_young {x y z α β : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 1 ≤ z) (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hαβ : α + β ≤ 1 / 2) : z * (x ^ α * y ^ β) ≤ x + y + z ^ 2 := by
  set γ := 1 - α - β with hγ
  have hγ2 : 1 / 2 ≤ γ := by linarith
  have hγ0 : 0 < γ := by linarith
  have hz0 : 0 ≤ z := by linarith
  have hw : α + β + γ = 1 := by rw [hγ]; ring
  have hamgm := Real.geom_mean_le_arith_mean3_weighted hα hβ hγ0.le hx hy
    (Real.rpow_nonneg hz0 (1 / γ)) hw
  have hzz : (z ^ (1 / γ)) ^ γ = z := by
    rw [← Real.rpow_mul hz0, one_div_mul_cancel hγ0.ne', Real.rpow_one]
  rw [hzz] at hamgm
  have hz2 : z ^ (1 / γ) ≤ z ^ 2 := by
    have h1 : 1 / γ ≤ 2 := by rw [div_le_iff₀ hγ0]; linarith
    calc z ^ (1 / γ) ≤ z ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hz h1
      _ = z ^ 2 := Real.rpow_two z
  have h1 : α * x ≤ x := mul_le_of_le_one_left hx (by linarith)
  have h2 : β * y ≤ y := mul_le_of_le_one_left hy (by linarith)
  have h3 : γ * z ^ (1 / γ) ≤ z ^ 2 :=
    (mul_le_of_le_one_left (Real.rpow_nonneg hz0 _) (by linarith)).trans hz2
  calc z * (x ^ α * y ^ β) = x ^ α * y ^ β * z := by ring
    _ ≤ α * x + β * y + γ * z ^ (1 / γ) := hamgm
    _ ≤ x + y + z ^ 2 := by linarith

/-- Cauchy–Schwarz for a sub-probability weight: `(∑ m g)² ≤ ∑ m g²`. -/
theorem rd11v2_cs {Ω : Type*} [Fintype Ω] (mm g : Ω → ℝ) (hm0 : ∀ ω, 0 ≤ mm ω)
    (hm1 : ∑ ω, mm ω ≤ 1) : (∑ ω, mm ω * g ω) ^ 2 ≤ ∑ ω, mm ω * g ω ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ (fun ω => Real.sqrt (mm ω))
    (fun ω => Real.sqrt (mm ω) * g ω)
  have e1 : ∀ ω, Real.sqrt (mm ω) * (Real.sqrt (mm ω) * g ω) = mm ω * g ω := fun ω => by
    rw [← mul_assoc, Real.mul_self_sqrt (hm0 ω)]
  have e2 : ∀ ω, Real.sqrt (mm ω) ^ 2 = mm ω := fun ω => Real.sq_sqrt (hm0 ω)
  have e3 : ∀ ω, (Real.sqrt (mm ω) * g ω) ^ 2 = mm ω * g ω ^ 2 := fun ω => by
    rw [mul_pow, Real.sq_sqrt (hm0 ω)]
  simp only [e1, e2, e3] at h
  have h0 : 0 ≤ ∑ ω, mm ω * g ω ^ 2 := Finset.sum_nonneg fun ω _ => mul_nonneg (hm0 ω) (sq_nonneg _)
  calc _ ≤ (∑ ω, mm ω) * ∑ ω, mm ω * g ω ^ 2 := h
    _ ≤ 1 * ∑ ω, mm ω * g ω ^ 2 := mul_le_mul_of_nonneg_right hm1 h0
    _ = _ := one_mul _

/-- **The per-η error of RD11-AT against the integrable majorant.** -/
theorem rd11v2_bound {AS AD X X4 sQ e1 e2 e3 p₀ p₁ a : ℝ} (hAS : 0 ≤ AS) (hAD : 0 ≤ AD)
    (hX : 0 ≤ X) (hX4 : X ^ 2 ≤ X4) (hsQ : 0 ≤ sQ) (he1 : 0 ≤ e1) (he2 : 0 ≤ e2) (he3 : 0 ≤ e3)
    (hp₁ : 2 < p₁) (hp₀ : p₁ < p₀) (ha : 2 ≤ a) (hpa : 1 / p₁ + 2 / a ≤ 1 / 2) :
    (1 + X) * (sQ * (e1 * (AS ^ (1 / p₀)) ^ (p₀ / p₁) * Real.sqrt AD ^ (1 / (2 * a)) +
        AS ^ (1 / p₀) * (e2 * (Real.sqrt AD ^ (1 / (2 * a))) ^ 2) +
        AS ^ (1 / p₀) * Real.sqrt AD ^ (1 / (2 * a)) * e3)) ≤
      sQ * (e1 + e2 + e3) * (AS + AD + 2 + 2 * X4) := by
  have hp₁0 : 0 < p₁ := by linarith
  have hp₀0 : 0 < p₀ := by linarith
  have ha0 : 0 < a := by linarith
  have eS1 : (AS ^ (1 / p₀)) ^ (p₀ / p₁) = AS ^ (1 / p₁) := by
    rw [← Real.rpow_mul hAS]; congr 1; field_simp
  have eD : Real.sqrt AD ^ (1 / (2 * a)) = AD ^ (1 / (4 * a)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hAD]; congr 1; field_simp; ring
  have eD2 : (Real.sqrt AD ^ (1 / (2 * a))) ^ 2 = AD ^ (1 / (2 * a)) := by
    rw [eD, ← Real.rpow_natCast, ← Real.rpow_mul hAD]; congr 1; push_cast; field_simp; ring
  rw [eS1, eD2, eD]
  have q1 : 1 / p₀ ≤ 1 / p₁ := one_div_le_one_div_of_le hp₁0 hp₀.le
  have q2 : 1 / (4 * a) ≤ 2 / a := by
    rw [div_le_div_iff₀ (by positivity) ha0]; nlinarith
  have q3 : 1 / (2 * a) ≤ 2 / a := by
    rw [div_le_div_iff₀ (by positivity) ha0]; nlinarith
  have hz : 1 ≤ 1 + X := by linarith
  have hy1 := rd11v2_young hAS hAD hz (α := 1 / p₁) (β := 1 / (4 * a)) (by positivity)
    (by positivity) (by linarith)
  have hy2 := rd11v2_young hAS hAD hz (α := 1 / p₀) (β := 1 / (2 * a)) (by positivity)
    (by positivity) (by linarith)
  have hy3 := rd11v2_young hAS hAD hz (α := 1 / p₀) (β := 1 / (4 * a)) (by positivity)
    (by positivity) (by linarith)
  have hzz : (1 + X) ^ 2 ≤ 2 + 2 * X4 := by nlinarith [sq_nonneg (1 - X)]
  have g1 : (1 + X) * (AS ^ (1 / p₁) * AD ^ (1 / (4 * a))) ≤ AS + AD + 2 + 2 * X4 := by linarith
  have g2 : (1 + X) * (AS ^ (1 / p₀) * AD ^ (1 / (2 * a))) ≤ AS + AD + 2 + 2 * X4 := by linarith
  have g3 : (1 + X) * (AS ^ (1 / p₀) * AD ^ (1 / (4 * a))) ≤ AS + AD + 2 + 2 * X4 := by linarith
  calc (1 + X) * (sQ * (e1 * AS ^ (1 / p₁) * AD ^ (1 / (4 * a)) +
        AS ^ (1 / p₀) * (e2 * AD ^ (1 / (2 * a))) + AS ^ (1 / p₀) * AD ^ (1 / (4 * a)) * e3))
      = sQ * (e1 * ((1 + X) * (AS ^ (1 / p₁) * AD ^ (1 / (4 * a)))) +
          e2 * ((1 + X) * (AS ^ (1 / p₀) * AD ^ (1 / (2 * a)))) +
          e3 * ((1 + X) * (AS ^ (1 / p₀) * AD ^ (1 / (4 * a))))) := by ring
    _ ≤ sQ * (e1 * (AS + AD + 2 + 2 * X4) + e2 * (AS + AD + 2 + 2 * X4) +
          e3 * (AS + AD + 2 + 2 * X4)) := by gcongr
    _ = sQ * (e1 + e2 + e3) * (AS + AD + 2 + 2 * X4) := by ring

theorem rd11v2_four_exp : 4 * Real.exp (-2) ≤ 1 := by
  have h1 := Real.exp_one_gt_d9
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have h5 : (2 : ℝ) ≤ Real.exp 1 := by linarith
  have h3 : (4 : ℝ) ≤ Real.exp 2 := by
    rw [h2]
    calc (4 : ℝ) = 2 * 2 := by norm_num
      _ ≤ Real.exp 1 * Real.exp 1 := mul_le_mul h5 h5 (by norm_num) (by positivity)
  rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos 2)]
  linarith

theorem rd11v2_K0 {S₀ CS CD CQs Et E₁ L : ℝ} (hL : 1 ≤ L) (_hS₀0 : 0 ≤ S₀)
    (hS₀ : S₀ ≤ 3 * Real.exp ((CQs - Et) * L)) (hEt : Et = |CS| + |CD| + E₁ + 2) :
    S₀ * (Real.exp (CS * L) + Real.exp (CD * L) + 2) ≤ 3 * Real.exp ((CQs - E₁) * L) := by
  have hL0 : 0 ≤ L := by linarith
  have a1 : Real.exp (CS * L) ≤ Real.exp ((|CS| + |CD|) * L) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith [le_abs_self CS, abs_nonneg CD]) hL0)
  have a2 : Real.exp (CD * L) ≤ Real.exp ((|CS| + |CD|) * L) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith [le_abs_self CD, abs_nonneg CS]) hL0)
  have a3 : (1 : ℝ) ≤ Real.exp ((|CS| + |CD|) * L) := Real.one_le_exp (by positivity)
  have hsum : Real.exp (CS * L) + Real.exp (CD * L) + 2 ≤ 4 * Real.exp ((|CS| + |CD|) * L) := by
    linarith
  have e4 : Real.exp (-2 * L) ≤ Real.exp (-2) := Real.exp_le_exp.2 (by linarith)
  have hexp : (CQs - Et) * L + (|CS| + |CD|) * L = (CQs - E₁) * L + (-2 * L) := by
    rw [hEt]; ring
  have h34 : ∀ a b : ℝ, 3 * Real.exp a * (4 * Real.exp b) = 3 * 4 * Real.exp (a + b) :=
    fun a b => by rw [Real.exp_add]; ring
  have h4 : 4 * Real.exp (-2 * L) ≤ 1 := le_trans (by linarith) rd11v2_four_exp
  calc S₀ * (Real.exp (CS * L) + Real.exp (CD * L) + 2)
      ≤ 3 * Real.exp ((CQs - Et) * L) * (4 * Real.exp ((|CS| + |CD|) * L)) :=
        mul_le_mul hS₀ hsum (by positivity) (by positivity)
    _ = 3 * Real.exp ((CQs - E₁) * L) * (4 * Real.exp (-2 * L)) := by
        rw [h34, h34, hexp]
    _ ≤ 3 * Real.exp ((CQs - E₁) * L) * 1 :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = 3 * Real.exp ((CQs - E₁) * L) := mul_one _

theorem rd11v2_mono {S₀ IAS IAD IX ES ED : ℝ} (hS₀0 : 0 ≤ S₀) (hIAS : IAS ≤ ES) (hIAD : IAD ≤ ED)
    (hES : 0 ≤ ES) (hED : 0 ≤ ED) (hIX : 0 ≤ IX) :
    S₀ * (IAS + IAD + 2 + 2 * IX) ≤ (1 + IX) * (S₀ * (ES + ED + 2)) := by
  have b1 : IAS + IAD + 2 + 2 * IX ≤ (1 + IX) * (ES + ED + 2) := by nlinarith
  calc S₀ * (IAS + IAD + 2 + 2 * IX) ≤ S₀ * ((1 + IX) * (ES + ED + 2)) :=
        mul_le_mul_of_nonneg_left b1 hS₀0
    _ = _ := by ring

open Classical in
theorem rd11_combine_v2 {d : ℕ} (hd : 2 ≤ d) (K : RDConst) (hK : K.Ok) {p₀ p₁ aH t₀ : ℝ}
    (hp₁ : 2 < p₁) (hp₀ : p₁ < p₀) (haH : 2 ≤ aH) (hpa : 1 / p₁ + 2 / aH ≤ 1 / 2)
    (ht₀ : 0 < t₀) (ht₀1 : t₀ ≤ 1) (rb bexp : ℕ) (ε ξ : ℝ) (κ c : ℚ) (B : ℕ) (CH CQ Ccap : ℝ)
    (r₁ : ℕ) (hadm : ReadoutAdm d K rb ξ κ c B CH CQ Ccap r₁) (ht₀u : t₀ ≤ K.ru B)
    (CS CD CQm CT Cd Cz Cv D : ℝ) (hCT : 0 ≤ CT) (hCd : 0 ≤ Cd) (hCz : 0 ≤ Cz) (hCv : 0 ≤ Cv)
    (hCH : Cz + Cv + Cd + 1 ≤ CH) (hcap : ((K.Caux : ℝ) + 1) * (CH + 1) ≤ Ccap) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} (P : DirectedProblem V d)
      (Qd : Quadrature d m) (R : ℕ) (Dp : V → ℚ) (n t : ℕ) (s T : ℝ), 0 < s → s < 1 / 2 →
      P.S.card ≤ n → P.DampSandwich (fun v => (Dp v : ℝ)) n → 0 ≤ T → T ≤ CT * scaleL n s →
      ∀ 𝓜 : RDModel2 P Qd t (cutL CH n s) (cutL CQ n s) r₁ κ c B,
        RDHyps2 hd 𝓜 K ε ξ Ccap (fun v => (Dp v : ℝ)) rb bexp n s T R →
        ∀ AS AD : 𝓜.base.ΦHid → ℝ,
        (∀ η, 0 ≤ AS η) → Integrable AS 𝓜.base.μΦ →
          ∫ η, AS η ∂𝓜.base.μΦ ≤ Real.exp (CS * scaleL n s) →
        (∀ η, 0 ≤ AD η) → Integrable AD 𝓜.base.μΦ →
          ∫ η, AD η ∂𝓜.base.μΦ ≤ Real.exp (CD * scaleL n s) →
        (∀ (η : 𝓜.base.ΦHid) (y : Fin 6 → ℂ), y ∈ readTorus t₀ (K.rz B) (K.rvv B) (K.re B) →
          𝓜.base.bareRev ξ n T (fun w ρ h hits =>
              ‖MvPolynomial.aeval y (𝓜.base.Sb ξ w ρ η h hits)‖ ^ p₀) ≤ AS η) →
        (∀ (η : 𝓜.base.ΦHid) (y : Fin 6 → ℂ), y ∈ readTorus t₀ (K.rz B) (K.rvv B) (K.re B) →
          𝓜.base.bareRev ξ n T (fun w ρ h hits =>
            ‖MvPolynomial.aeval y (𝓜.Db2 ξ w ρ η h hits)‖ ^ (2 * aH)) ≤ Real.sqrt (AD η)) →
        (Integrable (fun η => 𝓜.base.tabE hd ξ n T (fun w Hh h D x =>
            Real.exp (4 * aH * Real.log 2 * (labHitCount P (𝓜.base.hitQ η Hh h) t w D x : ℝ))))
            𝓜.base.μΦ ∧
          ∫ η, 𝓜.base.tabE hd ξ n T (fun w Hh h D x =>
            Real.exp (4 * aH * Real.log 2 * (labHitCount P (𝓜.base.hitQ η Hh h) t w D x : ℝ)))
              ∂𝓜.base.μΦ ≤ Real.exp (CQm * scaleL n s)) →
        (∀ w : Word d t, P.live w → ∀ (ρ : Fin t → Fin m) (η : 𝓜.base.ΦHid) (α : ℕ × ℕ × ℕ)
          (k β : ℕ), k ≤ cutL CH n s →
          coefRet α k β (∑ 𝔭 ∈ univ.filter (𝓜.base.PValid w ρ η), 𝓜.base.wPl w ρ η 𝔭) =
            ∑ h : 𝓜.base.Hd, ((𝓜.base.hLaw ξ h : ℝ) : ℂ) *
              ∑ hits : Fin (t + 1) → Fin (cutL CH n s + 1),
              ((∏ τ : Fin (t + 1), revHitLaw d (cutL CH n s) κ c τ (hits τ) : ℝ) : ℂ) *
              ∑ x : Fin t → Fin (4 + 4) → ReqLab (cutL CQ n s) d,
                ((∏ j, ∏ i, (reqLabLaw d B (cutL CQ n s) (x j i) : ℝ) : ℝ) : ℂ) *
                  coefRet α k β (𝓜.base.Qb w ρ η h x * 𝓜.base.Sb ξ w ρ η h hits *
                    𝓜.Db2 ξ w ρ η h hits)) →
        ∀ (α : ℕ × ℕ × ℕ) (k β : ℕ), ((α.1 + α.2.1 + α.2.2 : ℕ) : ℝ) ≤ Cd * scaleL n s →
          k ≤ cutL Cz n s → β ≤ cutL Cv n s →
          ∃ f : Fn d, InGaugeT P (readTable P (cutL CH n s) κ c B (cutL CQ n s) r₁)
              (gaugeExp C₁ n s) f ∧
            (P.toTree hd).levelNormSq (fun tt w => f tt w -
              levFn t (fun w => (𝓜.base.phiLet w α k β).re) tt w) t ≤
              Real.exp (-D * scaleL n s) ^ 2 := by
  obtain ⟨Cc, hCc0, hCm⟩ := CritFPTAS.AH.clip_mix
  obtain ⟨hξ0, hξ1, hκ, hc, hB2, hCH0, -, -, hr₁⟩ := hadm
  have hK' := hK
  obtain ⟨-, -, -, -, -, -, hrad, hCQs0, -, -, -, -, -⟩ := hK'
  obtain ⟨-, hrz, -, hrv, hre⟩ := hrad B
  -- the constants, fixed before the instance
  set CQs : ℝ := K.CQs B Ccap with hCQsdef
  set lam : ℝ := -Real.log (min (min t₀ (K.rz B)) (min (K.rvv B) (min (K.re B) 1))) with hlamdef
  set CW : ℝ := lam * (Cd + Cz + Cv + Ccap + 3) + Ccap + 2 with hCWdef
  set E₁ : ℝ := CW + CQs + |CQm| + |D| + 4 with hE₁def
  set Et : ℝ := |CS| + |CD| + E₁ + 2 with hEtdef
  set Cb : ℝ := Et * p₁ / (p₀ - p₁) with hCbdef
  set C₃ : ℝ := 2 * Et with hC₃def
  have hϱ0 : 0 < min (min t₀ (K.rz B)) (min (K.rvv B) (min (K.re B) 1)) :=
    lt_min (lt_min ht₀ hrz) (lt_min hrv (lt_min hre one_pos))
  have hlam0 : 0 ≤ lam := neg_nonneg.2 (Real.log_nonpos hϱ0.le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hCaux : (0 : ℝ) ≤ K.Caux := Nat.cast_nonneg _
  have hCcap0 : 0 ≤ Ccap := by nlinarith
  have hCW0 : 0 ≤ CW := by positivity
  have hCQs : 0 ≤ CQs := hCQs0 B Ccap
  have hE₁0 : 0 ≤ E₁ := by positivity
  have hEt0 : 0 ≤ Et := by positivity
  have hCb0 : 0 ≤ Cb := div_nonneg (mul_nonneg hEt0 (by linarith)) (by linarith)
  have hC₃0 : 0 ≤ C₃ := by positivity
  refine ⟨5 + CT + CW + Cc + CQs + C₃ + Cb + Et, by positivity, ?_⟩
  intro V _ _ m P Qd R Dp n t s T hs0 hs1 hn hDS hT0 hT1 𝓜₂ hH₂ AS AD hAS0 hASi hASint hAD0 hADi
    hADint hS hD hQ hRD5 α k β hα hk hβ
  -- the fold (FOLD): a v1 instance at the true threshold, constants `foldK d K`, loss `ε₁`
  obtain ⟨ε₁, hH⟩ := fold_hyps hd 𝓜₂ K ε ξ Ccap _ rb bexp n s T R hH₂
  have hK₁ : (foldK d K).Ok := foldK_ok hK
  change ∃ f : Fn d, InGaugeT P (readTable P (cutL CH n s) κ c B (cutL CQ n s) r₁)
      (gaugeExp (5 + CT + CW + Cc + CQs + C₃ + Cb + Et) n s) f ∧
    (P.toTree hd).levelNormSq (fun tt w => f tt w -
      levFn t (fun w => (𝓜₂.fold.phiLet w α k β).re) tt w) t ≤ Real.exp (-D * scaleL n s) ^ 2
  set 𝓜 := 𝓜₂.fold with h𝓜def
  set L : ℝ := scaleL n s with hLdef
  have hL1 : 1 ≤ L := CritFPTAS.AH.one_le_scaleL hs0 hs1
  have hL0 : 0 ≤ L := by linarith
  have hDp : ∀ v, 0 ≤ (Dp v : ℝ) ∧ (Dp v : ℝ) ≤ 2 := fun v => by
    have := P.sdl_sandwich_bounds hDS v; constructor <;> linarith [this.1, this.2]
  have hR : rb + 2 ≤ r₁ := by omega
  -- the retained degrees are kept by the readout (`|α|, k, β ≤ H`)
  have hcut : ∀ {C : ℝ}, C ≤ CH → cutL C n s ≤ cutL CH n s := fun h =>
    Nat.ceil_mono (mul_le_mul_of_nonneg_right h hL0)
  have hkH : k ≤ cutL CH n s := hk.trans (hcut (by linarith))
  have hβH : β ≤ cutL CH n s := hβ.trans (hcut (by linarith))
  have hαH : α.1 + α.2.1 + α.2.2 ≤ cutL CH n s := by
    have h1 : ((α.1 + α.2.1 + α.2.2 : ℕ) : ℝ) ≤ CH * L :=
      hα.trans (mul_le_mul_of_nonneg_right (by linarith) hL0)
    exact_mod_cast h1.trans (Nat.le_ceil _)
  have hceil : ∀ {C : ℝ}, 0 ≤ C → ((cutL C n s : ℕ) : ℝ) ≤ C * L + 1 := fun hC =>
    (Nat.ceil_lt_add_one (mul_nonneg hC hL0)).le
  -- the Fourier weight
  have hWb := rd11_weight_bound ht₀ hrz hrv hre hL1 α k β hα
    ((Nat.cast_le.2 hk).trans (hceil hCz)) ((Nat.cast_le.2 hβ).trans (hceil hCv)) (cutL Ccap n s)
    (hceil hCcap0)
  -- the clipping levels, the hit cutoff and the mixture accuracies
  set M : ℕ := cutL C₃ n s with hMdef
  set δ₁ : ℝ := Real.exp (-D * L) / (16 * Real.exp (CW * L)) with hδ₁def
  have hδ₁ : 0 < δ₁ := by positivity
  -- the v2 moment hypotheses on the fold, at each hidden datum
  have hSf : ∀ (η : 𝓜.ΦHid) (y : Fin 6 → ℂ), y ∈ readTorus t₀ (K.rz B) (K.rvv B) (K.re B) →
      𝓜.bareRev ξ n T (fun w ρ h hits => ‖MvPolynomial.aeval y (𝓜.Sb ξ w ρ η h hits)‖ ^ p₀) ≤
        AS η := fun η y hy => hS η y hy
  have hDf : ∀ (η : 𝓜₂.base.ΦHid) (y : Fin 6 → ℂ), y ∈ readTorus t₀ (K.rz B) (K.rvv B) (K.re B) →
      𝓜.bareRev ξ n T (fun w ρ h hits =>
        ‖MvPolynomial.aeval y (𝓜.Db ξ w ρ η h hits)‖ ^ (2 * aH)) ≤ Real.sqrt (AD η) := by
    intro η y hy
    have e : (fun (w : Word d t) (ρ : Fin t → Fin m) (h : 𝓜₂.base.Hd)
        (hits : Fin (t + 1) → Fin (cutL CH n s + 1)) =>
          ‖MvPolynomial.aeval y (𝓜₂.fold.Db ξ w ρ η h hits)‖ ^ (2 * aH)) =
        (fun w ρ h hits => ‖MvPolynomial.aeval y (𝓜₂.Db2 ξ w ρ η h hits)‖ ^ (2 * aH)) := by
      funext w ρ h hits; rw [fold_Db]
    show 𝓜₂.base.bareRev ξ n T (fun (w : Word d t) (ρ : Fin t → Fin m) (h : 𝓜₂.base.Hd)
        (hits : Fin (t + 1) → Fin (cutL CH n s + 1)) =>
          ‖MvPolynomial.aeval y (𝓜₂.fold.Db ξ w ρ η h hits)‖ ^ (2 * aH)) ≤ _
    rw [e]
    exact hD η y hy
  have hRD5f : ∀ w : Word d t, P.live w → ∀ (ρ : Fin t → Fin m) (η : 𝓜₂.base.ΦHid),
      coefRet α k β (∑ 𝔭 ∈ univ.filter (𝓜₂.base.PValid w ρ η), 𝓜₂.base.wPl w ρ η 𝔭) =
        ∑ h : 𝓜₂.base.Hd, ((𝓜₂.base.hLaw ξ h : ℝ) : ℂ) *
          ∑ hits : Fin (t + 1) → Fin (cutL CH n s + 1),
          ((∏ τ : Fin (t + 1), revHitLaw d (cutL CH n s) κ c τ (hits τ) : ℝ) : ℂ) *
          ∑ x : Fin t → Fin (4 + 4) → ReqLab (cutL CQ n s) d,
            ((∏ j, ∏ i, (reqLabLaw d B (cutL CQ n s) (x j i) : ℝ) : ℝ) : ℂ) *
              coefRet α k β (𝓜₂.base.Qb w ρ η h x * 𝓜₂.base.Sb ξ w ρ η h hits *
                𝓜₂.fold.Db ξ w ρ η h hits) := by
    intro w hw ρ η
    simp only [fold_Db]
    exact hRD5 w hw ρ η α k β hkH
  have hcore := fun η => rd11_core_at (@CritFPTAS.AH.rd_transport) (@CritFPTAS.AH.revLab_law)
    (@CritFPTAS.AH.clip_wsum) hCm hCc0 𝓜 hd hK₁ hH ⟨hξ0, hξ1⟩ hκ hc hB2 hR hDp hT0 hp₁ hp₀ haH
    hpa ht₀ ht₀u (hAS0 η) (Real.sqrt_nonneg (AD η)) η (hSf η) (hDf η) α k β hRD5f (Cb * L)
    (Et * L) δ₁ M hδ₁ hWb
  -- the convex set of level values of the gauge ball
  set Ntot : ℝ := Real.sqrt ((⌊((n : ℝ) + 1) * T⌋₊ : ℝ) + 1) * 1 *
    (|cstar d| * (2 * Real.exp (CW * L) * (Cc * (‖(𝓜.scaleQ : ℂ)‖ * 2 ^ (M + 1)) *
      Real.exp (Cb * L + Et * L)))) with hNtotdef
  set Sset : Set (Word d t → ℝ) := {x | ∃ f : Fn d,
    InGaugeT P (readTable P (cutL CH n s) κ c B (cutL CQ n s) r₁) Ntot f ∧
      ∀ w, f t w = x w} with hSsetdef
  have hconv : Convex ℝ Sset := by
    rintro x ⟨f, hf, hfx⟩ y ⟨f', hf', hfy⟩ a b ha hb hab
    refine ⟨fun t w => a * f t w + b * f' t w, ?_, fun w => ?_⟩
    · refine ((hf.smul a).add (hf'.smul b)).mono ?_
      rw [abs_of_nonneg ha, abs_of_nonneg hb, ← add_mul, hab, one_mul]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hfx, hfy]
  -- the integrand and its integrability (RD4 (a))
  set c₀ : Word d t → ℝ := fun w => maskV P n T t w * cstar d * P.dampU (fun v => (Dp v : ℝ)) rb bexp t w
    with hc₀def
  set Gf : 𝓜.ΦHid → Word d t → ℝ := fun η w => if P.live w then (∑ ρ : Fin t → Fin m,
      (postW Qd w ρ : ℂ) * ((c₀ w : ℂ) *
        coefRet α k β (∑ 𝔭 ∈ univ.filter (𝓜.PValid w ρ η), 𝓜.wPl w ρ η 𝔭))).re else 0
    with hGfdef
  have hint : ∀ w : Word d t, P.live w → ∀ ρ : Fin t → Fin m,
      Integrable (fun η => coefRet α k β (∑ 𝔭 ∈ univ.filter (𝓜.PValid w ρ η), 𝓜.wPl w ρ η 𝔭))
        𝓜.μΦ := fun w hw ρ => (hH.phidef w hw ρ α k β hαH hkH hβH).1
  have hintC : ∀ w : Word d t, P.live w → Integrable (fun η => ∑ ρ : Fin t → Fin m,
      (postW Qd w ρ : ℂ) * ((c₀ w : ℂ) *
        coefRet α k β (∑ 𝔭 ∈ univ.filter (𝓜.PValid w ρ η), 𝓜.wPl w ρ η 𝔭))) 𝓜.μΦ :=
    fun w hw => integrable_finsetSum _ fun ρ _ => ((hint w hw ρ).const_mul _).const_mul _
  have hGint : ∀ w, Integrable (fun η => Gf η w) 𝓜.μΦ := by
    intro w
    by_cases hw : P.live w
    · simp only [hGfdef, if_pos hw]
      exact (hintC w hw).re
    · simp only [hGfdef, if_neg hw]
      exact integrable_zero _ _ _
  -- the error majorant (weighted AM–GM, `X² ≤ X₄`; R-M2 proof change 4)
  obtain ⟨hLw, hLw1⟩ := rd11_hLaw_facts 𝓜 hd hH ⟨hξ0, hξ1⟩
  have hm0 : ∀ ω, 0 ≤ rd11Mass 𝓜 hd ξ n T ω := rd11_mass_nonneg 𝓜 hd n hLw
  have hm1 := rd11_sum_mass_le 𝓜 hd n T hLw hLw1
  -- the moment bounds, re-typed on the fold's hidden space
  let AS' : 𝓜.ΦHid → ℝ := fun η => AS η
  let AD' : 𝓜.ΦHid → ℝ := fun η => AD η
  have hASi' : Integrable AS' 𝓜.μΦ := hASi
  have hADi' : Integrable AD' 𝓜.μΦ := hADi
  have hASint' : ∫ η, AS' η ∂𝓜.μΦ ≤ Real.exp (CS * L) := hASint
  have hADint' : ∫ η, AD' η ∂𝓜.μΦ ≤ Real.exp (CD * L) := hADint
  set X : 𝓜.ΦHid → ℝ := fun η => 𝓜.tabE hd ξ n T (fun w Hh h D x =>
    Real.exp (2 * aH * Real.log 2 * (labHitCount P (𝓜.hitQ η Hh h) t w D x : ℝ))) with hXdef
  set X4 : 𝓜.ΦHid → ℝ := fun η => 𝓜.tabE hd ξ n T (fun w Hh h D x =>
    Real.exp (4 * aH * Real.log 2 * (labHitCount P (𝓜.hitQ η Hh h) t w D x : ℝ))) with hX4def
  have hX0 : ∀ η, 0 ≤ X η := fun η => by
    simp only [hXdef]; rw [rd11_tabE_eq]
    exact Finset.sum_nonneg fun ω _ => mul_nonneg (hm0 ω) (Real.exp_pos _).le
  have hXX4 : ∀ η, X η ^ 2 ≤ X4 η := fun η => by
    simp only [hXdef, hX4def]
    rw [rd11_tabE_eq, rd11_tabE_eq]
    refine (rd11v2_cs _ _ hm0 hm1).trans (le_of_eq (Finset.sum_congr rfl fun ω _ => ?_))
    rw [← Real.exp_nat_mul]; congr 2; push_cast; ring
  set e1 : ℝ := Real.exp (-(Cb * L) * (p₀ - p₁) / p₁) with he1
  set e2 : ℝ := Real.exp (-(Et * L)) with he2
  set e3 : ℝ := Real.exp (-(2 * aH * Real.log 2 * ((M : ℝ) + 1))) ^ (1 / (2 * aH)) with he3
  set S₀ : ℝ := 𝓜.scaleQ * (e1 + e2 + e3) with hS₀def
  have hsQ := hH.normQ
  have hS₀0 : 0 ≤ S₀ := by
    have := hsQ.2.2.1
    have : 0 ≤ e3 := Real.rpow_nonneg (Real.exp_pos _).le _
    positivity
  set ef : 𝓜.ΦHid → ℝ := fun η => cstar d * Real.exp (CW * L) *
    (S₀ * (AS' η + AD' η + 2 + 2 * X4 η) + 2 * δ₁) with hefdef
  have hX4i : Integrable X4 𝓜.μΦ := hQ.1
  have i1 : Integrable (fun η => AS' η + AD' η) 𝓜.μΦ := hASi'.add hADi'
  have i2 : Integrable (fun η => AS' η + AD' η + 2) 𝓜.μΦ := i1.add (integrable_const 2)
  have i3 : Integrable (fun η => 2 * X4 η) 𝓜.μΦ := hX4i.const_mul 2
  have i4 : Integrable (fun η => AS' η + AD' η + 2 + 2 * X4 η) 𝓜.μΦ := i2.add i3
  have i5 : Integrable (fun η => S₀ * (AS' η + AD' η + 2 + 2 * X4 η)) 𝓜.μΦ := i4.const_mul S₀
  have i6 : Integrable (fun η => S₀ * (AS' η + AD' η + 2 + 2 * X4 η) + 2 * δ₁) 𝓜.μΦ :=
    i5.add (integrable_const _)
  have hefi : Integrable ef 𝓜.μΦ := i6.const_mul (cstar d * Real.exp (CW * L))
  have hefint : ∫ η, ef η ∂𝓜.μΦ = cstar d * Real.exp (CW * L) *
      (S₀ * ((∫ η, AS' η ∂𝓜.μΦ) + (∫ η, AD' η ∂𝓜.μΦ) + 2 + 2 * ∫ η, X4 η ∂𝓜.μΦ) + 2 * δ₁) := by
    simp only [hefdef]
    rw [integral_const_mul, integral_add i5 (integrable_const _), integral_const_mul,
      integral_add i2 i3, integral_add i1 (integrable_const _), integral_add hASi' hADi',
      integral_const_mul, integral_const, integral_const]
    simp
  -- the per-`η` approximation
  have happ : ∀ η, ∃ x ∈ Sset, Real.sqrt (∑ w, liveMass (P.toTree hd) w * (Gf η w - x w) ^ 2) ≤
      ef η := by
    intro η
    obtain ⟨f, hf, herr⟩ := hcore η
    refine ⟨fun w => f t w, ⟨f, hf, fun w => rfl⟩, herr.trans ?_⟩
    have hb := rd11v2_bound (hAS0 η) (hAD0 η) (hX0 η) (hXX4 η) hsQ.2.2.1 (Real.exp_pos _).le
      (Real.exp_pos _).le (Real.rpow_nonneg (Real.exp_pos _).le _) hp₁ hp₀ haH hpa
      (e1 := e1) (e2 := e2) (e3 := e3)
    have hcs0 := (va_cstar_pos hd).le
    show _ ≤ cstar d * Real.exp (CW * L) * (S₀ * (AS' η + AD' η + 2 + 2 * X4 η) + 2 * δ₁)
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hcs0 (Real.exp_pos _).le)
    have : (1 + X η) * (𝓜.scaleQ * (e1 * (AS η ^ (1 / p₀)) ^ (p₀ / p₁) *
        Real.sqrt (AD η) ^ (1 / (2 * aH)) +
        AS η ^ (1 / p₀) * (e2 * (Real.sqrt (AD η) ^ (1 / (2 * aH))) ^ 2) +
        AS η ^ (1 / p₀) * Real.sqrt (AD η) ^ (1 / (2 * aH)) * e3)) ≤
        S₀ * (AS' η + AD' η + 2 + 2 * X4 η) := by
      rw [hS₀def]; exact hb
    linarith
  have hδ₂ : 0 < Real.exp (-D * L) / 4 := by positivity
  obtain ⟨x, ⟨f, hf, hfx⟩, hx⟩ := rd11_mixL2 𝓜.μΦ (fun w => liveMass (P.toTree hd) w)
    (fun w => liveMass_nonneg _ w) (rd11_sum_liveMass_le hd P t) Sset hconv Gf hGint ef hefi
    happ hδ₂
  -- the gauge
  have hsQ := hH.normQ
  refine ⟨f, hf.mono ?_, ?_⟩
  · have := rd11_gauge_le (CW := CW) (Cc := Cc) (Cb := Cb) (Cb' := Et) hd hs0 hs1 hLdef hT1
      hCT hCc0 hsQ.2.2.1 hsQ.2.2.2.1 (hceil hC₃0) (M := M)
    unfold gaugeExp
    exact this
  -- the error: `Re Φ^let = ∫ G` on live histories
  have hphi : ∀ w : Word d t, P.live w → (𝓜.phiLet w α k β).re = ∫ η, Gf η w ∂𝓜.μΦ := by
    intro w hw
    simp only [hGfdef, if_pos hw]
    have hre := integral_re (hintC w hw)
    simp only [RCLike.re_to_complex] at hre
    rw [hre, integral_finsetSum _ fun ρ _ => ((hint w hw ρ).const_mul _).const_mul _]
    unfold RDModel.phiLet
    congr 1
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [integral_const_mul, integral_const_mul, (hH.phidef w hw ρ α k β hαH hkH hβH).2]
  rw [levelNormSq_eq]
  have hsum : ∑ w : Word d t, liveMass (P.toTree hd) w *
      (f t w - levFn t (fun w => (𝓜.phiLet w α k β).re) t w) ^ 2 =
      ∑ w : Word d t, liveMass (P.toTree hd) w * ((∫ η, Gf η w ∂𝓜.μΦ) - x w) ^ 2 := by
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [levFn_self, hfx]
    by_cases hw : P.live w
    · rw [hphi w hw]; ring
    · have h0 : liveMass (P.toTree hd) w = 0 := by
        unfold liveMass
        split_ifs with h1
        · exact absurd h1 hw
        · rfl
      rw [h0, zero_mul, zero_mul]
  rw [hsum]
  have hS0 : 0 ≤ ∑ w : Word d t, liveMass (P.toTree hd) w * ((∫ η, Gf η w ∂𝓜.μΦ) - x w) ^ 2 :=
    Finset.sum_nonneg fun w _ => mul_nonneg (liveMass_nonneg _ w) (sq_nonneg _)
  -- the budget
  have hS₀ : S₀ ≤ 3 * Real.exp ((CQs - Et) * L) := by
    have hM2 : 2 * (|(0 : ℝ)| + |(0 : ℝ)| + Et) * L ≤ (M : ℝ) := by
      have : 2 * Et * L ≤ (M : ℝ) := by rw [hMdef]; unfold cutL; rw [hC₃def]; exact Nat.le_ceil _
      simpa using this
    have := rd11_K0_le (CS := 0) (CD := 0) (E₁ := Et) (CQs := CQs) hL1 hp₁ hp₀ haH hM2
      hsQ.2.2.2.1
    simp only [abs_zero, zero_add, zero_mul, Real.exp_zero, Real.one_rpow, one_pow, mul_one,
      one_mul] at this
    have key : S₀ = 𝓜.scaleQ * (Real.exp (-(Et * p₁ / (p₀ - p₁) * L) * (p₀ - p₁) / p₁) +
        Real.exp (-(Et * L)) + Real.exp (-(2 * aH * Real.log 2 * ((M : ℝ) + 1))) ^ (1 / (2 * aH))) := by
      rw [hS₀def, he1, he2, he3, hCbdef]
    rw [key]; exact this
  have hK₀ : S₀ * (Real.exp (CS * L) + Real.exp (CD * L) + 2) ≤
      3 * Real.exp ((CQs - E₁) * L) := rd11v2_K0 hL1 hS₀0 hS₀ hEtdef
  have hIX0 : 0 ≤ ∫ η, X4 η ∂𝓜.μΦ := integral_nonneg fun η => by
    simp only [hX4def]; rw [rd11_tabE_eq]
    exact Finset.sum_nonneg fun ω _ => mul_nonneg (hm0 ω) (Real.exp_pos _).le
  have hmono : S₀ * ((∫ η, AS' η ∂𝓜.μΦ) + (∫ η, AD' η ∂𝓜.μΦ) + 2 + 2 * ∫ η, X4 η ∂𝓜.μΦ) ≤
      (1 + ∫ η, X4 η ∂𝓜.μΦ) * (S₀ * (Real.exp (CS * L) + Real.exp (CD * L) + 2)) :=
    rd11v2_mono hS₀0 hASint' hADint' (Real.exp_pos _).le (Real.exp_pos _).le hIX0
  have hcs0 := (va_cstar_pos hd).le
  have hcs2 : cstar d ≤ 2 := rd11_cstar_le_two hd
  have hK₀0 : 0 ≤ S₀ * (Real.exp (CS * L) + Real.exp (CD * L) + 2) := by positivity
  have hQ2' : ∫ η, X4 η ∂𝓜.μΦ ≤ Real.exp (CQm * L) := hQ.2
  have hfin := rd11_final_arith (D := D) (CQm := CQm) hL1 hE₁def hcs0 hcs2 hK₀0 hK₀ hQ2' hδ₁def
  have hint_le : ∫ η, ef η ∂𝓜.μΦ ≤ cstar d * Real.exp (CW * L) *
      ((1 + ∫ η, X4 η ∂𝓜.μΦ) * (S₀ * (Real.exp (CS * L) + Real.exp (CD * L) + 2)) + 2 * δ₁) := by
    rw [hefint]
    exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hcs0 (Real.exp_pos _).le)
  have hx' : Real.sqrt (∑ w : Word d t, liveMass (P.toTree hd) w *
      ((∫ η, Gf η w ∂𝓜.μΦ) - x w) ^ 2) ≤ Real.exp (-D * L) := by linarith
  calc ∑ w : Word d t, liveMass (P.toTree hd) w * ((∫ η, Gf η w ∂𝓜.μΦ) - x w) ^ 2
      = Real.sqrt (∑ w : Word d t, liveMass (P.toTree hd) w *
          ((∫ η, Gf η w ∂𝓜.μΦ) - x w) ^ 2) ^ 2 := (Real.sq_sqrt hS0).symm
    _ ≤ Real.exp (-D * L) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hx' 2

end CritFPTAS.AH.N2
