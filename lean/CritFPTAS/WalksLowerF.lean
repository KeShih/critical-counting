import CritFPTAS.WalksLowerE

/-!
# `lem:lowerflow` from the lost-flow bound

`lowerflow_of_lostflow` proves green.tex Lemma `lem:lowerflow` from the lost-flow bound
`⟨g - Σ_R g̃_R, g⟩ ≤ C₁(D₀) + C₂ B / K₀` (a hypothesis here; proved from Lemma `lem:goodrows`
in `WalksLostD.lean`).
-/

namespace CritFPTAS
namespace Walks

open Finset Matrix

universe u

/-- **Lemma `lem:lowerflow`** from the lost-flow bound (green.tex eq. `lostflow`, in the form
used: `⟨g - Σ_R g̃_R, g⟩ ≤ C₁(d,D₀) + C₂(d) B/K₀`), which is the hypothesis `hlost`
(discharged by `lostflow_of_goodrows`). -/
theorem lowerflow_of_lostflow (d : ℕ) (hd : 2 ≤ d)
    (hlost : ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ D₀ : ℕ, 1 ≤ D₀ → ∃ C₁ : ℝ, ∀ K₀ : ℝ, 1 ≤ K₀ →
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (σ : SlotLabel G d) (a : V),
      (∀ a', ∑ v, visit G d a' v ^ 2 ≤ ∑ v, visit G d a v ^ 2) →
      (gvec σ a - fun q => ∑ k ∈ scaleSet G d a, gtil σ a K₀ D₀ k q) ⬝ᵥ gvec σ a ≤
        C₁ + C₂ * (∑ v, visit G d a v ^ 2) / K₀) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∃ D₀ : ℕ, 1 ≤ D₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ,
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ (σ : SlotLabel G d) (a : V),
        (∀ a', ∑ v, visit G d a' v ^ 2 ≤ ∑ v, visit G d a v ^ 2) →
        c * ∑ v, visit G d a v ^ 2 - C ≤ Phi σ a K₀ D₀ := by
  obtain ⟨C₂, hC₂, hlost⟩ := hlost
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  -- K₀
  set K₀ : ℝ := max 1 (8 * C₂)
  have hK₀ : 1 ≤ K₀ := le_max_left _ _
  have hK₀C : C₂ / K₀ ≤ 1 / 8 := by
    rw [div_le_iff₀ (by linarith)]; have := le_max_right 1 (8 * C₂); linarith
  -- α
  set α : ℕ := ⌈Real.log (48 * ((d : ℝ) + 1))⌉₊ + 1
  have hα : 1 ≤ α := by omega
  have hαband : 2 * ((d : ℝ) + 1) * (Real.exp (3 - 2 ^ (α + 1)) + 2 * Real.exp (-α)) ≤ 1 / 8 := by
    have h1 : Real.exp (3 - 2 ^ (α + 1)) ≤ Real.exp (-α) := by
      apply Real.exp_le_exp.2
      have : (α : ℝ) + 3 ≤ 2 ^ (α + 1) := by
        have : α + 3 ≤ 2 ^ (α + 1) := by
          have h := Nat.lt_two_pow_self (n := α + 1)
          have : 2 * (α + 1) ≤ 2 ^ (α + 1) := by
            rw [pow_succ]; have := Nat.lt_two_pow_self (n := α); omega
          omega
        exact_mod_cast this
      linarith
    have h2 : Real.exp (-α) ≤ 1 / (48 * ((d : ℝ) + 1)) := by
      have hl : Real.log (48 * ((d : ℝ) + 1)) ≤ α := by
        have := Nat.le_ceil (Real.log (48 * ((d : ℝ) + 1)))
        simp only [α]; push_cast; linarith
      rw [Real.exp_neg, one_div]
      apply inv_anti₀ (by positivity)
      calc 48 * ((d : ℝ) + 1) = Real.exp (Real.log (48 * ((d : ℝ) + 1))) :=
            (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp α := Real.exp_le_exp.2 hl
    have h3 : 0 ≤ Real.exp (-α) := (Real.exp_pos _).le
    calc 2 * ((d : ℝ) + 1) * (Real.exp (3 - 2 ^ (α + 1)) + 2 * Real.exp (-α))
        ≤ 2 * ((d : ℝ) + 1) * (3 * (1 / (48 * ((d : ℝ) + 1)))) := by gcongr; linarith
      _ = 1 / 8 := by field_simp; ring
  -- ε, η, D₀
  set ε : ℝ := 8 * (2 * α + 1)
  have hε0 : 0 < ε := by positivity
  set η : ℝ := 1 / (4 * ε * ((d : ℝ) + 1))
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ ε := by simp only [ε]; nlinarith [(Nat.cast_nonneg α : (0 : ℝ) ≤ α)]
    nlinarith
  have hεη : ε * η * ((d : ℝ) + 1) = 1 / 4 := by simp only [η]; field_simp
  obtain ⟨D₀, hD₀, hD⟩ := exists_D0 hd hη0
  obtain ⟨C₁, hC₁⟩ := hlost D₀ hD₀
  -- the (T4) constant
  set E : ℝ := 2 * ((d : ℝ) + 1)
  set bb : ℝ := 1 / (d : ℝ)
  set C₄ : ℝ := 2 * E ^ 2 + 8 * E / (1 - bb) +
    2 * (2 * (2 * E ^ 2 + 8 * E / (1 - bb)) + 4 * E / (1 - bb ^ 2))
  refine ⟨K₀, hK₀, D₀, hD₀, 5 / (8 * ε), by positivity,
    (2 * C₁ + 2 * C₄ + 96 * D₀ * ((d : ℝ) + 1)) / ε, ?_⟩
  intro V _ _ G _ hdeg σ a hmax
  set B := ∑ v, visit G d a v ^ 2
  set g := gvec σ a
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun v _ => sq_nonneg _
  have hgg : B ≤ g ⬝ᵥ g := by
    have := gvec_sq_ge σ a (by omega)
    have hc : (1 : ℝ) ≤ (d : ℝ) ^ 2 / ((d : ℝ) + 1) := by
      rw [le_div_iff₀ hd1]; nlinarith
    nlinarith
  have hT4 : (g - σ.Jm *ᵥ g) ⬝ᵥ (g - σ.Jm *ᵥ g) ≤ C₄ := by
    have h := t4_graph σ a hd hdeg
    have h0 : 0 ≤ (g - (portU V d * (portU V d)ᵀ) *ᵥ g) ⬝ᵥ
        (g - (portU V d * (portU V d)ᵀ) *ᵥ g) := Finset.sum_nonneg fun q _ => mul_self_nonneg _
    simp only at h
    linarith
  have hL := hC₁ K₀ hK₀ V G hdeg σ a hmax
  have hcore := lower_core σ a hd hdeg K₀ D₀ α hD₀ hα hη0.le hη1 hD hL hT4
  have hLB : C₂ * B / K₀ ≤ B / 8 := by
    rw [mul_comm, mul_div_assoc]; nlinarith [mul_le_mul_of_nonneg_left hK₀C hB0]
  have hεη' : ε * η * ((d : ℝ) + 1) * B = B / 4 := by rw [hεη]; ring
  have hband' : 2 * ((d : ℝ) + 1) * (Real.exp (3 - 2 ^ (α + 1)) + 2 * Real.exp (-α)) * B ≤ B / 8 :=
    by nlinarith [mul_le_mul_of_nonneg_right hαband hB0]
  have key : 5 / 8 * B - (2 * C₁ + 2 * C₄ + 96 * D₀ * ((d : ℝ) + 1)) ≤ ε * Phi σ a K₀ D₀ := by
    simp only [ε] at hεη' hcore ⊢
    nlinarith [hcore, hεη', hband', hLB, hgg]
  rw [show 5 / (8 * ε) * B - (2 * C₁ + 2 * C₄ + 96 * D₀ * ((d : ℝ) + 1)) / ε =
    (5 / 8 * B - (2 * C₁ + 2 * C₄ + 96 * D₀ * ((d : ℝ) + 1))) / ε by field_simp]
  rw [div_le_iff₀ hε0]; linarith

end Walks
end CritFPTAS
