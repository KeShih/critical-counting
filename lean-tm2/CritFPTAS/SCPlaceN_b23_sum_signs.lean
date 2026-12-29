import CritFPTAS.SCPlaceDefs

/-!
# Node proof `b23_sum_signs` (`SCPlaceN_b23_sum_signs`)

Proves `SCPlace.N.b23_sum_signs` verbatim (`placement.md:72`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCPlace.N

open Finset Real

/-- `(B23)` summability over both signs with support price `e^{ηh}` and multi-label product sum (`placement.md:72`). -/
theorem b23_sum_signs_proof {d : ℕ} {ε' c η C Cinf : ℝ} (hc : 0 < c) (hη0 : 0 ≤ η) (hηc : η < c)
    (hC : 0 ≤ C) (hCinf : 0 ≤ Cinf) :
    (∀ (m₀ n : ℕ),
      ∑ h ∈ Icc 1 n, (2 : ℝ) * Real.exp (η * (h : ℝ)) *
        (C * ((d : ℝ)⁻¹) ^ m₀ * Real.exp (ε' * (m₀ : ℝ) - c * (h : ℝ))) ≤
      (2 * C / (1 - Real.exp (-(c - η)))) * ((d : ℝ)⁻¹) ^ m₀ * Real.exp (ε' * (m₀ : ℝ))) ∧
    (∀ (k : ℕ) (hor m₀ : Fin k → ℕ),
      ∑ σ ∈ Fintype.piFinset (fun ℓ : Fin k => b22Choices (hor ℓ)),
        ∏ ℓ : Fin k, Real.exp (η * (altHor (σ ℓ) : ℝ)) *
          (match σ ℓ with
            | none => Cinf * ((d : ℝ)⁻¹) ^ m₀ ℓ * Real.exp (ε' * (m₀ ℓ : ℝ))
            | some (h, _) => C * ((d : ℝ)⁻¹) ^ m₀ ℓ * Real.exp (ε' * (m₀ ℓ : ℝ) - c * (h : ℝ))) ≤
      ∏ ℓ : Fin k, (Cinf + 2 * C / (1 - Real.exp (-(c - η)))) *
        ((d : ℝ)⁻¹) ^ m₀ ℓ * Real.exp (ε' * (m₀ ℓ : ℝ))) := by
  set r := Real.exp (-(c - η)) with hrdef
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h1r : 0 < 1 - r := by linarith
  have hpart1 : ∀ (m₀ n : ℕ),
      ∑ h ∈ Icc 1 n, (2 : ℝ) * Real.exp (η * (h : ℝ)) *
        (C * ((d : ℝ)⁻¹) ^ m₀ * Real.exp (ε' * (m₀ : ℝ) - c * (h : ℝ))) ≤
      (2 * C / (1 - r)) * ((d : ℝ)⁻¹) ^ m₀ * Real.exp (ε' * (m₀ : ℝ)) := by
    intro m₀ n
    set A := 2 * C * ((d : ℝ)⁻¹) ^ m₀ * Real.exp (ε' * (m₀ : ℝ))
    have hA0 : 0 ≤ A := by positivity
    have hterm : ∀ h ∈ Icc 1 n,
        (2 : ℝ) * Real.exp (η * (h : ℝ)) *
          (C * ((d : ℝ)⁻¹) ^ m₀ * Real.exp (ε' * (m₀ : ℝ) - c * (h : ℝ))) =
        A * r ^ h := by
      intro h _
      rw [hrdef, ← Real.exp_nat_mul]
      have hexp : Real.exp (η * (h : ℝ)) * Real.exp (ε' * (m₀ : ℝ) - c * (h : ℝ)) =
          Real.exp (ε' * (m₀ : ℝ)) * Real.exp ((h : ℝ) * -(c - η)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      dsimp [A]
      calc (2 : ℝ) * Real.exp (η * (h : ℝ)) *
              (C * ((d : ℝ)⁻¹) ^ m₀ * Real.exp (ε' * (m₀ : ℝ) - c * (h : ℝ)))
          = 2 * C * ((d : ℝ)⁻¹) ^ m₀ *
              (Real.exp (η * (h : ℝ)) * Real.exp (ε' * (m₀ : ℝ) - c * (h : ℝ))) := by ring
        _ = 2 * C * ((d : ℝ)⁻¹) ^ m₀ *
              (Real.exp (ε' * (m₀ : ℝ)) * Real.exp ((h : ℝ) * -(c - η))) := by rw [hexp]
        _ = _ := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hIcc : Icc 1 n = Ico 1 (n + 1) := rfl
    rw [hIcc]
    have hgeom : ∑ h ∈ Ico 1 (n + 1), r ^ h ≤ 1 / (1 - r) := by
      calc ∑ h ∈ Ico 1 (n + 1), r ^ h ≤ r ^ 1 / (1 - r) := geom_sum_Ico_le_of_lt_one hr0 hr1
        _ ≤ 1 / (1 - r) := div_le_div_of_nonneg_right (by simpa using hr1.le) h1r.le
    calc A * ∑ h ∈ Ico 1 (n + 1), r ^ h
        ≤ A * (1 / (1 - r)) := mul_le_mul_of_nonneg_left hgeom hA0
      _ = (2 * C / (1 - r)) * ((d : ℝ)⁻¹) ^ m₀ * Real.exp (ε' * (m₀ : ℝ)) := by
          dsimp [A]; ring
  refine ⟨hpart1, ?_⟩
  intro k hor m₀
  let F : Fin k → Option (ℕ × Bool) → ℝ := fun ℓ α =>
    Real.exp (η * (altHor α : ℝ)) *
      (match α with
        | none => Cinf * ((d : ℝ)⁻¹) ^ m₀ ℓ * Real.exp (ε' * (m₀ ℓ : ℝ))
        | some (h, _) => C * ((d : ℝ)⁻¹) ^ m₀ ℓ * Real.exp (ε' * (m₀ ℓ : ℝ) - c * (h : ℝ)))
  change ∑ σ ∈ Fintype.piFinset (fun ℓ : Fin k => b22Choices (hor ℓ)), ∏ ℓ : Fin k, F ℓ (σ ℓ) ≤ _
  rw [← Finset.prod_univ_sum (fun ℓ : Fin k => b22Choices (hor ℓ)) F]
  dsimp only [F]
  refine Finset.prod_le_prod₀ (fun ℓ _ => Finset.sum_nonneg fun α _ => by
    cases α with
    | none => simp only [altHor]; positivity
    | some p => cases p with | mk h b => simp only [altHor]; positivity) fun ℓ _ => ?_
  unfold b22Choices
  have hnone : none ∉ (Icc 1 (hor ℓ)).biUnion
      fun h => ({some (h, true), some (h, false)} : Finset (Option (ℕ × Bool))) := by simp
  rw [Finset.sum_insert hnone]
  have hdisj : Set.PairwiseDisjoint (Icc 1 (hor ℓ) : Set ℕ)
      (fun h => ({some (h, true), some (h, false)} : Finset (Option (ℕ × Bool)))) := by
    intro a _ b _ hab
    change Disjoint ({some (a, true), some (a, false)} : Finset (Option (ℕ × Bool)))
      {some (b, true), some (b, false)}
    rw [Finset.disjoint_left]
    intro x ha hb
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with hb | hb <;> simp_all
  rw [Finset.sum_biUnion hdisj]
  have hzero : Real.exp (η * (altHor none : ℝ)) *
      (Cinf * ((d : ℝ)⁻¹) ^ m₀ ℓ * Real.exp (ε' * (m₀ ℓ : ℝ))) =
      Cinf * ((d : ℝ)⁻¹) ^ m₀ ℓ * Real.exp (ε' * (m₀ ℓ : ℝ)) := by
    simp [altHor]
  rw [hzero]
  have hpair : ∀ h ∈ Icc 1 (hor ℓ),
      ∑ α ∈ ({some (h, true), some (h, false)} : Finset (Option (ℕ × Bool))),
        Real.exp (η * (altHor α : ℝ)) *
          (match α with
            | none => Cinf * ((d : ℝ)⁻¹) ^ m₀ ℓ * Real.exp (ε' * (m₀ ℓ : ℝ))
            | some (h', _) => C * ((d : ℝ)⁻¹) ^ m₀ ℓ * Real.exp (ε' * (m₀ ℓ : ℝ) - c * (h' : ℝ))) =
      (2 : ℝ) * Real.exp (η * (h : ℝ)) *
        (C * ((d : ℝ)⁻¹) ^ m₀ ℓ * Real.exp (ε' * (m₀ ℓ : ℝ) - c * (h : ℝ))) := by
    intro h _
    rw [Finset.sum_pair (by simp : (some (h, true) : Option (ℕ × Bool)) ≠ some (h, false))]
    simp only [altHor]
    ring
  rw [Finset.sum_congr rfl hpair]
  have h1 := hpart1 (m₀ ℓ) (hor ℓ)
  calc Cinf * ((d : ℝ)⁻¹) ^ m₀ ℓ * Real.exp (ε' * (m₀ ℓ : ℝ)) +
        ∑ h ∈ Icc 1 (hor ℓ), (2 : ℝ) * Real.exp (η * (h : ℝ)) *
          (C * ((d : ℝ)⁻¹) ^ m₀ ℓ * Real.exp (ε' * (m₀ ℓ : ℝ) - c * (h : ℝ)))
      ≤ Cinf * ((d : ℝ)⁻¹) ^ m₀ ℓ * Real.exp (ε' * (m₀ ℓ : ℝ)) +
        (2 * C / (1 - r)) * ((d : ℝ)⁻¹) ^ m₀ ℓ * Real.exp (ε' * (m₀ ℓ : ℝ)) :=
        add_le_add le_rfl h1
    _ = (Cinf + 2 * C / (1 - r)) * ((d : ℝ)⁻¹) ^ m₀ ℓ * Real.exp (ε' * (m₀ ℓ : ℝ)) := by ring

end CritFPTAS.SCPlace.N
