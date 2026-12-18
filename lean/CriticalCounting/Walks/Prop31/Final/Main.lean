import CriticalCounting.Walks.Prop31.Final.MainInst
import CriticalCounting.Walks.Prop31.Reduce

/-!
# Walks Prop 3.1, lane L18 (Final): Proposition 6.1, Proposition 3.1 and the unconditional QPTAS

Paper (*Critical Ising and hard-core counting by compressing walks*): Proposition 6.1 (§6, proved in
§§7–9), hence Lemma 4.1 (§6), Proposition 3.1 (§§3–4) and Theorem 1 part 2 (the quasipolynomial
time bound of the hard-core algorithm at `λ_c`).

## Main statements
* **`prop61Unit`**: `Final.Prop61Unit d` (Prop 6.1 for unit inputs) for every `d ≥ 2`, with
  `c₀ = c0f d`, `K₀ = 5`, and, for `S = c_S L^{K_S}`, `C_P` the maximum of the explicit thresholds,
  `C₁ = kT + 1`, `C_β = max(C_β⁸, 3, k_γ + 1)`, `C_α = K_S + 6`.
* **`prop61`**: `Lift.Prop61 d` for every `d ≥ 2`.
* **`prop31`**: `HardCore.Prop31 d` for every `d ≥ 2`.
* **`hcAlgM_quasipoly_unconditional`**: `Cost.hcAlgM_quasipoly` without its hypothesis `Prop31`.
-/

noncomputable section

open Real

namespace CriticalCounting.Walks.Prop31.Final

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.WordA
  CriticalCounting.Walks.Prop31.Wire9 CriticalCounting.HardCore.Walk CriticalCounting.Ising.Cost

variable {d : ℕ}

/-- **Proposition 6.1 for unit inputs.** -/
theorem prop61Unit (hd : 2 ≤ d) : Prop61Unit d := by
  obtain ⟨L₈, C₈, Cβ₈, K₈, hL₈, hC₈, hcore, hw⟩ := exists_consts hd
  obtain ⟨Cm, hCm, γm, hγm, hmdiv⟩ := exists_mdiv
  refine ⟨c0f d, 5, fun cS KS hcS hKS => ?_⟩
  refine ⟨(max (2) (max (L₈) (max (8 * cbf d) (max (γm⁻¹) (max ((convG d)⁻¹) (max ((cCar1 d + 1) * cγ d hd) (max (2 * ((d : ℝ) + 2) * cS) (max (cCar2 d * cR1 d * cS) (max (13) (max (2 + 4 + 2 * cEf d cS Cm * ((2 * (4 + KS) + 12).factorial : ℝ)) (max (2 + 4 + cX d hd cS Cm * c2 d * (c7 d cS C₈ + 2) * ((kX d KS + 8 + k7 KS K₈).factorial : ℝ)) (max (2 + 5 + cTT (cM8 d C₈) cS (√(bubbleConst d)) (cEbf d C₈) * (((8 + K₈) + 2 * KS + 12).factorial : ℝ)) ((cT d hd cS C₈ Cm)))))))))))))), kT d KS K₈ + 1, Cβf d Cβ₈, KS + 6, ?_⟩
  intro V _ _ G _ P hinj Sst L hL m hm ℓ σ q ρ hq hℓ hW3 hdens hW1 hW2 s hs Vb hVb1 hVb2 β hβ0
    hβ α hα0 hα hT st D hA hC σs u hu
  have hlog : 0 ≤ log ((Fintype.card V : ℝ) + 2) := log_nonneg (by
    have : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _; linarith)
  have hCPL : (max (2) (max (L₈) (max (8 * cbf d) (max (γm⁻¹) (max ((convG d)⁻¹) (max ((cCar1 d + 1) * cγ d hd) (max (2 * ((d : ℝ) + 2) * cS) (max (cCar2 d * cR1 d * cS) (max (13) (max (2 + 4 + 2 * cEf d cS Cm * ((2 * (4 + KS) + 12).factorial : ℝ)) (max (2 + 4 + cX d hd cS Cm * c2 d * (c7 d cS C₈ + 2) * ((kX d KS + 8 + k7 KS K₈).factorial : ℝ)) (max (2 + 5 + cTT (cM8 d C₈) cS (√(bubbleConst d)) (cEbf d C₈) * (((8 + K₈) + 2 * KS + 12).factorial : ℝ)) ((cT d hd cS C₈ Cm)))))))))))))) ≤ (L : ℝ) := by linarith
  have th : ∀ x : ℝ, x ≤ (max (2) (max (L₈) (max (8 * cbf d) (max (γm⁻¹) (max ((convG d)⁻¹) (max ((cCar1 d + 1) * cγ d hd) (max (2 * ((d : ℝ) + 2) * cS) (max (cCar2 d * cR1 d * cS) (max (13) (max (2 + 4 + 2 * cEf d cS Cm * ((2 * (4 + KS) + 12).factorial : ℝ)) (max (2 + 4 + cX d hd cS Cm * c2 d * (c7 d cS C₈ + 2) * ((kX d KS + 8 + k7 KS K₈).factorial : ℝ)) (max (2 + 5 + cTT (cM8 d C₈) cS (√(bubbleConst d)) (cEbf d C₈) * (((8 + K₈) + 2 * KS + 12).factorial : ℝ)) ((cT d hd cS C₈ Cm)))))))))))))) → x ≤ (L : ℝ) := fun x hx => hx.trans hCPL
  have t0 : 2 ≤ (max (2) (max (L₈) (max (8 * cbf d) (max (γm⁻¹) (max ((convG d)⁻¹) (max ((cCar1 d + 1) * cγ d hd) (max (2 * ((d : ℝ) + 2) * cS) (max (cCar2 d * cR1 d * cS) (max (13) (max (2 + 4 + 2 * cEf d cS Cm * ((2 * (4 + KS) + 12).factorial : ℝ)) (max (2 + 4 + cX d hd cS Cm * c2 d * (c7 d cS C₈ + 2) * ((kX d KS + 8 + k7 KS K₈).factorial : ℝ)) (max (2 + 5 + cTT (cM8 d C₈) cS (√(bubbleConst d)) (cEbf d C₈) * (((8 + K₈) + 2 * KS + 12).factorial : ℝ)) ((cT d hd cS C₈ Cm)))))))))))))) := le_max_left _ _
  have t1 : L₈ ≤ (max (2) (max (L₈) (max (8 * cbf d) (max (γm⁻¹) (max ((convG d)⁻¹) (max ((cCar1 d + 1) * cγ d hd) (max (2 * ((d : ℝ) + 2) * cS) (max (cCar2 d * cR1 d * cS) (max (13) (max (2 + 4 + 2 * cEf d cS Cm * ((2 * (4 + KS) + 12).factorial : ℝ)) (max (2 + 4 + cX d hd cS Cm * c2 d * (c7 d cS C₈ + 2) * ((kX d KS + 8 + k7 KS K₈).factorial : ℝ)) (max (2 + 5 + cTT (cM8 d C₈) cS (√(bubbleConst d)) (cEbf d C₈) * (((8 + K₈) + 2 * KS + 12).factorial : ℝ)) ((cT d hd cS C₈ Cm)))))))))))))) := le_max_of_le_right (le_max_left _ _)
  have t2 : 8 * cbf d ≤ (max (2) (max (L₈) (max (8 * cbf d) (max (γm⁻¹) (max ((convG d)⁻¹) (max ((cCar1 d + 1) * cγ d hd) (max (2 * ((d : ℝ) + 2) * cS) (max (cCar2 d * cR1 d * cS) (max (13) (max (2 + 4 + 2 * cEf d cS Cm * ((2 * (4 + KS) + 12).factorial : ℝ)) (max (2 + 4 + cX d hd cS Cm * c2 d * (c7 d cS C₈ + 2) * ((kX d KS + 8 + k7 KS K₈).factorial : ℝ)) (max (2 + 5 + cTT (cM8 d C₈) cS (√(bubbleConst d)) (cEbf d C₈) * (((8 + K₈) + 2 * KS + 12).factorial : ℝ)) ((cT d hd cS C₈ Cm)))))))))))))) := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have t3 : γm⁻¹ ≤ (max (2) (max (L₈) (max (8 * cbf d) (max (γm⁻¹) (max ((convG d)⁻¹) (max ((cCar1 d + 1) * cγ d hd) (max (2 * ((d : ℝ) + 2) * cS) (max (cCar2 d * cR1 d * cS) (max (13) (max (2 + 4 + 2 * cEf d cS Cm * ((2 * (4 + KS) + 12).factorial : ℝ)) (max (2 + 4 + cX d hd cS Cm * c2 d * (c7 d cS C₈ + 2) * ((kX d KS + 8 + k7 KS K₈).factorial : ℝ)) (max (2 + 5 + cTT (cM8 d C₈) cS (√(bubbleConst d)) (cEbf d C₈) * (((8 + K₈) + 2 * KS + 12).factorial : ℝ)) ((cT d hd cS C₈ Cm)))))))))))))) := le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  have t4 : (convG d)⁻¹ ≤ (max (2) (max (L₈) (max (8 * cbf d) (max (γm⁻¹) (max ((convG d)⁻¹) (max ((cCar1 d + 1) * cγ d hd) (max (2 * ((d : ℝ) + 2) * cS) (max (cCar2 d * cR1 d * cS) (max (13) (max (2 + 4 + 2 * cEf d cS Cm * ((2 * (4 + KS) + 12).factorial : ℝ)) (max (2 + 4 + cX d hd cS Cm * c2 d * (c7 d cS C₈ + 2) * ((kX d KS + 8 + k7 KS K₈).factorial : ℝ)) (max (2 + 5 + cTT (cM8 d C₈) cS (√(bubbleConst d)) (cEbf d C₈) * (((8 + K₈) + 2 * KS + 12).factorial : ℝ)) ((cT d hd cS C₈ Cm)))))))))))))) := le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))
  have t5 : (cCar1 d + 1) * cγ d hd ≤ (max (2) (max (L₈) (max (8 * cbf d) (max (γm⁻¹) (max ((convG d)⁻¹) (max ((cCar1 d + 1) * cγ d hd) (max (2 * ((d : ℝ) + 2) * cS) (max (cCar2 d * cR1 d * cS) (max (13) (max (2 + 4 + 2 * cEf d cS Cm * ((2 * (4 + KS) + 12).factorial : ℝ)) (max (2 + 4 + cX d hd cS Cm * c2 d * (c7 d cS C₈ + 2) * ((kX d KS + 8 + k7 KS K₈).factorial : ℝ)) (max (2 + 5 + cTT (cM8 d C₈) cS (√(bubbleConst d)) (cEbf d C₈) * (((8 + K₈) + 2 * KS + 12).factorial : ℝ)) ((cT d hd cS C₈ Cm)))))))))))))) := le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))))
  have t6 : 2 * ((d : ℝ) + 2) * cS ≤ (max (2) (max (L₈) (max (8 * cbf d) (max (γm⁻¹) (max ((convG d)⁻¹) (max ((cCar1 d + 1) * cγ d hd) (max (2 * ((d : ℝ) + 2) * cS) (max (cCar2 d * cR1 d * cS) (max (13) (max (2 + 4 + 2 * cEf d cS Cm * ((2 * (4 + KS) + 12).factorial : ℝ)) (max (2 + 4 + cX d hd cS Cm * c2 d * (c7 d cS C₈ + 2) * ((kX d KS + 8 + k7 KS K₈).factorial : ℝ)) (max (2 + 5 + cTT (cM8 d C₈) cS (√(bubbleConst d)) (cEbf d C₈) * (((8 + K₈) + 2 * KS + 12).factorial : ℝ)) ((cT d hd cS C₈ Cm)))))))))))))) := le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))))
  have t7 : cCar2 d * cR1 d * cS ≤ (max (2) (max (L₈) (max (8 * cbf d) (max (γm⁻¹) (max ((convG d)⁻¹) (max ((cCar1 d + 1) * cγ d hd) (max (2 * ((d : ℝ) + 2) * cS) (max (cCar2 d * cR1 d * cS) (max (13) (max (2 + 4 + 2 * cEf d cS Cm * ((2 * (4 + KS) + 12).factorial : ℝ)) (max (2 + 4 + cX d hd cS Cm * c2 d * (c7 d cS C₈ + 2) * ((kX d KS + 8 + k7 KS K₈).factorial : ℝ)) (max (2 + 5 + cTT (cM8 d C₈) cS (√(bubbleConst d)) (cEbf d C₈) * (((8 + K₈) + 2 * KS + 12).factorial : ℝ)) ((cT d hd cS C₈ Cm)))))))))))))) := le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))))))
  have t8 : 13 ≤ (max (2) (max (L₈) (max (8 * cbf d) (max (γm⁻¹) (max ((convG d)⁻¹) (max ((cCar1 d + 1) * cγ d hd) (max (2 * ((d : ℝ) + 2) * cS) (max (cCar2 d * cR1 d * cS) (max (13) (max (2 + 4 + 2 * cEf d cS Cm * ((2 * (4 + KS) + 12).factorial : ℝ)) (max (2 + 4 + cX d hd cS Cm * c2 d * (c7 d cS C₈ + 2) * ((kX d KS + 8 + k7 KS K₈).factorial : ℝ)) (max (2 + 5 + cTT (cM8 d C₈) cS (√(bubbleConst d)) (cEbf d C₈) * (((8 + K₈) + 2 * KS + 12).factorial : ℝ)) ((cT d hd cS C₈ Cm)))))))))))))) := le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))))))
  have t9 : 2 + 4 + 2 * cEf d cS Cm * ((2 * (4 + KS) + 12).factorial : ℝ) ≤ (max (2) (max (L₈) (max (8 * cbf d) (max (γm⁻¹) (max ((convG d)⁻¹) (max ((cCar1 d + 1) * cγ d hd) (max (2 * ((d : ℝ) + 2) * cS) (max (cCar2 d * cR1 d * cS) (max (13) (max (2 + 4 + 2 * cEf d cS Cm * ((2 * (4 + KS) + 12).factorial : ℝ)) (max (2 + 4 + cX d hd cS Cm * c2 d * (c7 d cS C₈ + 2) * ((kX d KS + 8 + k7 KS K₈).factorial : ℝ)) (max (2 + 5 + cTT (cM8 d C₈) cS (√(bubbleConst d)) (cEbf d C₈) * (((8 + K₈) + 2 * KS + 12).factorial : ℝ)) ((cT d hd cS C₈ Cm)))))))))))))) := le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))))))))
  have t10 : 2 + 4 + cX d hd cS Cm * c2 d * (c7 d cS C₈ + 2) * ((kX d KS + 8 + k7 KS K₈).factorial : ℝ) ≤ (max (2) (max (L₈) (max (8 * cbf d) (max (γm⁻¹) (max ((convG d)⁻¹) (max ((cCar1 d + 1) * cγ d hd) (max (2 * ((d : ℝ) + 2) * cS) (max (cCar2 d * cR1 d * cS) (max (13) (max (2 + 4 + 2 * cEf d cS Cm * ((2 * (4 + KS) + 12).factorial : ℝ)) (max (2 + 4 + cX d hd cS Cm * c2 d * (c7 d cS C₈ + 2) * ((kX d KS + 8 + k7 KS K₈).factorial : ℝ)) (max (2 + 5 + cTT (cM8 d C₈) cS (√(bubbleConst d)) (cEbf d C₈) * (((8 + K₈) + 2 * KS + 12).factorial : ℝ)) ((cT d hd cS C₈ Cm)))))))))))))) := le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))))))))
  have t11 : 2 + 5 + cTT (cM8 d C₈) cS (√(bubbleConst d)) (cEbf d C₈) * (((8 + K₈) + 2 * KS + 12).factorial : ℝ) ≤ (max (2) (max (L₈) (max (8 * cbf d) (max (γm⁻¹) (max ((convG d)⁻¹) (max ((cCar1 d + 1) * cγ d hd) (max (2 * ((d : ℝ) + 2) * cS) (max (cCar2 d * cR1 d * cS) (max (13) (max (2 + 4 + 2 * cEf d cS Cm * ((2 * (4 + KS) + 12).factorial : ℝ)) (max (2 + 4 + cX d hd cS Cm * c2 d * (c7 d cS C₈ + 2) * ((kX d KS + 8 + k7 KS K₈).factorial : ℝ)) (max (2 + 5 + cTT (cM8 d C₈) cS (√(bubbleConst d)) (cEbf d C₈) * (((8 + K₈) + 2 * KS + 12).factorial : ℝ)) ((cT d hd cS C₈ Cm)))))))))))))) := le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))))))))))
  have t12 : cT d hd cS C₈ Cm ≤ (max (2) (max (L₈) (max (8 * cbf d) (max (γm⁻¹) (max ((convG d)⁻¹) (max ((cCar1 d + 1) * cγ d hd) (max (2 * ((d : ℝ) + 2) * cS) (max (cCar2 d * cR1 d * cS) (max (13) (max (2 + 4 + 2 * cEf d cS Cm * ((2 * (4 + KS) + 12).factorial : ℝ)) (max (2 + 4 + cX d hd cS Cm * c2 d * (c7 d cS C₈ + 2) * ((kX d KS + 8 + k7 KS K₈).factorial : ℝ)) (max (2 + 5 + cTT (cM8 d C₈) cS (√(bubbleConst d)) (cEbf d C₈) * (((8 + K₈) + 2 * KS + 12).factorial : ℝ)) ((cT d hd cS C₈ Cm)))))))))))))) := le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_rfl))))))))))))
  have hLn : 2 + log ((Fintype.card V : ℝ) + 2) ≤ (L : ℝ) := by
    have := th _ t0
    linarith [show (2 : ℝ) ≤ (max (2) (max (L₈) (max (8 * cbf d) (max (γm⁻¹) (max ((convG d)⁻¹) (max ((cCar1 d + 1) * cγ d hd) (max (2 * ((d : ℝ) + 2) * cS) (max (cCar2 d * cR1 d * cS) (max (13) (max (2 + 4 + 2 * cEf d cS Cm * ((2 * (4 + KS) + 12).factorial : ℝ)) (max (2 + 4 + cX d hd cS Cm * c2 d * (c7 d cS C₈ + 2) * ((kX d KS + 8 + k7 KS K₈).factorial : ℝ)) (max (2 + 5 + cTT (cM8 d C₈) cS (√(bubbleConst d)) (cEbf d C₈) * (((8 + K₈) + 2 * KS + 12).factorial : ℝ)) ((cT d hd cS C₈ Cm)))))))))))))) from t0]
  have hL8 : L₈ + log ((Fintype.card V : ℝ) + 2) ≤ (L : ℝ) := by
    have : L₈ ≤ (max (2) (max (L₈) (max (8 * cbf d) (max (γm⁻¹) (max ((convG d)⁻¹) (max ((cCar1 d + 1) * cγ d hd) (max (2 * ((d : ℝ) + 2) * cS) (max (cCar2 d * cR1 d * cS) (max (13) (max (2 + 4 + 2 * cEf d cS Cm * ((2 * (4 + KS) + 12).factorial : ℝ)) (max (2 + 4 + cX d hd cS Cm * c2 d * (c7 d cS C₈ + 2) * ((kX d KS + 8 + k7 KS K₈).factorial : ℝ)) (max (2 + 5 + cTT (cM8 d C₈) cS (√(bubbleConst d)) (cEbf d C₈) * (((8 + K₈) + 2 * KS + 12).factorial : ℝ)) ((cT d hd cS C₈ Cm)))))))))))))) := t1
    linarith
  have hsR : (s : ℝ) ≤ (L : ℝ) := by exact_mod_cast hs
  have hmain := inst_bound hd hL₈ hC₈ hcore hw hCm hγm hmdiv hcS hKS P hinj Sst hLn hL8
    (th _ t2) (th _ t3) (th _ t4) (th _ t5) (th _ t6) (th _ t7) (th _ t8) (th _ t9) (th _ t10)
    (th _ t11) hm hq hℓ hW3 hdens hW1 hW2 hsR hVb1 hVb2 hβ0 hβ hα0 hα hT hA hC σs u hu
  have hL1 : (1 : ℝ) ≤ L := by linarith [Geom.two_le_L hLn]
  exact PB.le_pow_succ hmain (th _ t12) (by linarith)

/-- **Proposition 6.1 (One added word)** for every `d ≥ 2`. -/
theorem prop61 (hd : 2 ≤ d) : Prop61 d := prop61_of_unit (prop61Unit hd)

/-- **Proposition 3.1** for every `d ≥ 2` (`Δ ≥ 3`). -/
theorem prop31 (hd : 2 ≤ d) : HardCore.Prop31 d := prop31_of_prop61 hd (prop61 hd)

/-- **The unconditional quasipolynomial time bound of the hard-core algorithm at `λ_c`**
(`Cost.hcAlgM_quasipoly` with its hypothesis `Prop31 (Δ − 1)` discharged). -/
theorem hcAlgM_quasipoly_unconditional {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    ∃ (C' : ℝ) (K' : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ Δ) → ∀ ε : ℚ, 0 < ε → ε < 1 →
        (Cost.hcAlgM G Δ ε).val = Alg.hcAlg G Δ ε ∧
        ((Cost.hcAlgM G Δ ε).time : ℝ) ≤
          Real.exp (C' * (1 + Real.log ((n + 2) / (ε : ℝ))) ^ K') + Cost.tAccQ (sizeQ ε) :=
  hcAlgM_quasipoly_of_prop61 hΔ (prop61 (by omega))

end CriticalCounting.Walks.Prop31.Final
