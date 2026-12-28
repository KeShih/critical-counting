import CritFPTAS.ConcreteEU4Defs

/-!
# ConcreteEU4: review-round watchpoint lemmas (`euok4`, review round 1)

Proved constraints that the constant package `c.Side d ∧ StopsLevelsCstOK d c Cm Cp rc ε₉` imposes on CA-1
(`reports/EUOK4-design.md` §6.1, watchpoint W-EPS), and the collapse of the fixed `ℰ_U` at the empty source.
`theta_lt` and `euFam4_empty` are the reviewer's `RevEUOK4b.theta_lt` and `RevEUOK4.rev_empty_EU`
(`scratch/review-euok4/Rev2.lean`, `Rev1.lean`), adopted verbatim up to names.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.ConcreteEU4.Watch

open Finset Real CritFPTAS CritFPTAS.ConcreteEU4 CritFPTAS.SC.Phi CritFPTAS.AH

/-- **(W-EPS, two-sided window for `eps`)**: `θ log d ≤ eps < A0 log d / (8 C₋ M1)`, `θ = 1 - α(1-ω)`. The upper
bound comes from `2 eps / A0 < c2 ≤ c2N9 ≤ log d / (4 C₋ M1)`, so a larger `C₋` tightens it. -/
theorem eps_window {d Cm Cp : ℕ} {c : ConcreteD.StopsCst} {rc : StopsRowCst} {ε₉ : ℝ}
    (hSide : c.Side d) (hCst : StopsLevelsCstOK d c Cm Cp rc ε₉) :
    (1 - c.α * (1 - c.ω)) * Real.log d ≤ c.eps ∧
      c.eps < c.A0 * Real.log d / (8 * Cm * c.M1) := by
  obtain ⟨hM, hβ, hκ, hκκ, hκN, hCg, hMCg, hCobs, hbp, hC5, hC15, hd, hA0, hA0M, hM1, heps,
    hCK, hCKe, hθ, hb, hbA, hbM, hbc, hc2, hεA, _⟩ := hSide
  obtain ⟨hA0_4, hCB_lt, hCm3, hCp3, hZ3pc, hC3nn, hC15r, hκr, hκ'pos, hκ'lt, hε9pos, hε9le,
    hbp', hbCm, hbCp, hc1le, hc2le⟩ := hCst
  refine ⟨hθ, ?_⟩
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hL : 0 < Real.log d := Real.log_pos hd1
  have hCm : (3 : ℝ) ≤ Cm := by exact_mod_cast hCm3
  have hM1r : (1 : ℝ) ≤ c.M1 := by exact_mod_cast hM1
  have hA0r : (4 : ℝ) ≤ c.A0 := by exact_mod_cast hA0_4
  have hc2' : c.c2 ≤ (1 / (c.M1 : ℝ)) / (4 * Cm) * Real.log d := by
    have := hc2le
    unfold SCLevels.c2N9 at this
    have hm : min ((1 / (c.M1 : ℝ)) / (4 * Cm)) (1 / 2 - 1 / (c.A0 : ℝ)) * Real.log d ≤
        (1 / (c.M1 : ℝ)) / (4 * Cm) * Real.log d :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hL.le
    linarith
  have h2 : 2 * c.eps / c.A0 < c.c2 := lt_of_lt_of_le hεA (min_le_right _ _)
  have hA0pos : (0 : ℝ) < c.A0 := by linarith
  have h3 : 2 * c.eps / c.A0 < (1 / (c.M1 : ℝ)) / (4 * Cm) * Real.log d := lt_of_lt_of_le h2 hc2'
  rw [div_lt_iff₀ hA0pos] at h3
  have hden : (0 : ℝ) < 8 * Cm * c.M1 := by positivity
  rw [lt_div_iff₀ hden]
  have e : (1 / (c.M1 : ℝ)) / (4 * Cm) * Real.log d * c.A0 * (4 * Cm * c.M1) = c.A0 * Real.log d := by
    field_simp
  have hpos : (0 : ℝ) < 4 * Cm * c.M1 := by positivity
  nlinarith

/-- **(W-θ)** The K5 rate deficit is small: `13 (1 - α(1-ω)) < 1` (reviewer's `RevEUOK4b.theta_lt`). -/
theorem theta_lt {d Cm Cp : ℕ} {c : ConcreteD.StopsCst} {rc : StopsRowCst} {ε₉ : ℝ}
    (hSide : c.Side d) (hCst : StopsLevelsCstOK d c Cm Cp rc ε₉) :
    13 * (1 - c.α * (1 - c.ω)) < 1 := by
  obtain ⟨hM, hβ, hκ, hκκ, hκN, hCg, hMCg, hCobs, hbp, hC5, hC15, hd, hA0, hA0M, hM1, heps,
    hCK, hCKe, hω, hb, hbA, hbM, hbc, hc2, hεA, _⟩ := hSide
  obtain ⟨hA0_4, hCB_lt, hCm3, hCp3, hZ3pc, hC3nn, hC15r, hκr, hκ'pos, hκ'lt, hε9pos, hε9le,
    hbp', hbCm, hbCp, hc1le, hc2le⟩ := hCst
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hL : 0 < Real.log d := Real.log_pos hd1
  set L := Real.log (d : ℝ)
  have hCm : (3 : ℝ) ≤ Cm := by exact_mod_cast hCm3
  have hM1r : (1 : ℝ) ≤ c.M1 := by exact_mod_cast hM1
  have hA0r : (4 : ℝ) ≤ c.A0 := by exact_mod_cast hA0_4
  have hA0Mr : (c.A0 : ℝ) ≤ c.M := by exact_mod_cast hA0M
  have hc2' : c.c2 ≤ (1 / (c.M1 : ℝ)) / (4 * Cm) * L := by
    have := hc2le
    unfold SCLevels.c2N9 at this
    have hm : min ((1 / (c.M1 : ℝ)) / (4 * Cm)) (1 / 2 - 1 / (c.A0 : ℝ)) * L ≤ (1 / (c.M1 : ℝ)) / (4 * Cm) * L :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hL.le
    linarith
  have h2 : 2 * c.eps / c.A0 < c.c2 := lt_of_lt_of_le hεA (min_le_right _ _)
  set X : ℝ := c.M * L / (Cm * c.M1)
  have hCmM1 : 0 < (Cm : ℝ) * c.M1 := by positivity
  have hX1 : 3 * X ≤ c.b * c.M / c.M1 := by
    have : 3 * L / Cm * c.M / c.M1 ≤ c.b * c.M / c.M1 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right hbCm (by positivity)
    have e : 3 * X = 3 * L / Cm * c.M / c.M1 := by
      simp only [X]; field_simp
    linarith
  have hX2 : 8 * c.eps < X := by
    have hA0pos : (0 : ℝ) < c.A0 := by linarith
    have h3 : 2 * c.eps / c.A0 < (1 / (c.M1 : ℝ)) / (4 * Cm) * L := lt_of_lt_of_le h2 hc2'
    rw [div_lt_iff₀ hA0pos] at h3
    have e : (1 / (c.M1 : ℝ)) / (4 * Cm) * L * c.A0 = c.A0 * L / (Cm * c.M1) / 4 := by
      field_simp
    have h4 : c.A0 * L / (Cm * c.M1) ≤ X := by
      simp only [X]
      apply div_le_div_of_nonneg_right _ hCmM1.le
      exact mul_le_mul_of_nonneg_right hA0Mr hL.le
    nlinarith
  have key : 13 * ((1 - c.α * (1 - c.ω)) * L) < L := by linarith
  by_contra hcon
  push_neg at hcon
  have := mul_le_mul_of_nonneg_right hcon hL.le
  linarith

/-- **(W-εT, necessary condition on CA-1's loss)**: at CA-1's `α = alphaK5T d εT = 1 - εT/(4 log d)` and
`ω = omegaT d εT = min (1/8) (εT/(4 log d))` (`ConcreteCA1L_K0.lean:25,28`), the stops constants force
`εT < 4 A0 log d / (15 C₋ M1)` (at `A0 = 4`, `M1 = 1`, `C₋ = CmT = 97`: `εT < log d / 90`). -/
theorem ca1_epsT_bound {d Cm Cp : ℕ} {c : ConcreteD.StopsCst} {rc : StopsRowCst} {ε₉ εT : ℝ}
    (hSide : c.Side d) (hCst : StopsLevelsCstOK d c Cm Cp rc ε₉) (hεT : 0 < εT)
    (hα : c.α = 1 - εT / (4 * Real.log d)) (hω : c.ω = min (1 / 8) (εT / (4 * Real.log d))) :
    εT < 4 * c.A0 * Real.log d / (15 * Cm * c.M1) := by
  have hd : 2 ≤ d := hSide.2.2.2.2.2.2.2.2.2.2.2.1
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hL : 0 < Real.log d := Real.log_pos hd1
  have hCm3 : 3 ≤ Cm := hCst.2.2.1
  have hCm : (3 : ℝ) ≤ Cm := by exact_mod_cast hCm3
  have hM1r : (1 : ℝ) ≤ c.M1 := by exact_mod_cast hSide.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hθ := theta_lt hSide hCst
  obtain ⟨hlow, hup⟩ := eps_window hSide hCst
  set L := Real.log (d : ℝ)
  set x : ℝ := εT / (4 * L) with hx
  have hxpos : 0 < x := by positivity
  have hεx : εT = 4 * L * x := by rw [hx]; field_simp
  rcases le_or_gt x (1 / 8) with hx8 | hx8
  · have hω' : c.ω = x := by rw [hω, min_eq_right hx8]
    rw [hα, hω'] at hlow
    have hq : (15 / 8 : ℝ) * x ≤ 1 - (1 - x) * (1 - x) := by nlinarith
    have hden : (0 : ℝ) < 8 * Cm * c.M1 := by positivity
    have h1 : (15 / 8 : ℝ) * x * L < c.A0 * L / (8 * Cm * c.M1) :=
      lt_of_le_of_lt (le_trans (mul_le_mul_of_nonneg_right hq hL.le) hlow) hup
    have hden' : (0 : ℝ) < 15 * Cm * c.M1 := by positivity
    rw [lt_div_iff₀ hden] at h1
    rw [hεx, lt_div_iff₀ hden']
    nlinarith
  · have hω' : c.ω = 1 / 8 := by rw [hω, min_eq_left hx8.le]
    rw [hα, hω'] at hθ
    exfalso
    nlinarith

/-- **(W-EMPTY)** At the empty source the fixed `ℰ_U` collapses to `Z + 𝒴` (reviewer's `RevEUOK4.rev_empty_EU`):
`stops_nonvac` carries no stops content beyond consistency. -/
theorem euFam4_empty {d m : ℕ} {Qd : Quadrature d m} (F : ReadoutAsm4.Fam4 d Qd) (c : ConcreteD.StopsCst)
    (κU : ℝ) (Cm Cp : ℕ) (p : ReadoutAsm.Par) (x : ReadoutAsm.Instc d) (τ : SCB25.KBDTol) (w : Word d x.t)
    (σp : Finset x.V × Finset x.V) (τ' : SCB26.PhiEnv F.K2 (F.inst p x).X.toV2) (a : A20At4 F p x) :
    euFam4 F c κU Cm Cp (fun _ x _ _ _ => emptyStopsSrc x.V d) p x τ w σp τ' a =
      Probe2A5.zWord x.P F.Src.Zfam w + Probe2A5.biasBare x.P w := by
  simp only [euFam4, SyF, ConcreteD.SyOf, SCStops.Sys.EU, SCStops.Sys.n17score]
  have : IsEmpty (emptyStopsSrc x.V d).ι := (inferInstance : IsEmpty Empty)
  have h0 : ∀ (f : (emptyStopsSrc x.V d).ι → ℝ), ∑ i, f i = 0 := fun f => Fintype.sum_empty f
  rw [h0, h0]; ring

end CritFPTAS.ConcreteEU4.Watch
