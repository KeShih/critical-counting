import CritFPTAS.CA1V2_P16_Connected

/-!
# P16 (`altOpusPI`). The required decomposition: uniqueness, hard-core form, necessity

CA1V2_P16_Connected.lean:94–124 (`required`, `separate`, `cost`, `estimate`);
combination.md:56,99 ((B21) with the required supports fixed); words.md:145 ((W2):
factorization of histories and coefficients).

`Connected.required Z A` is defined by recursion from the identity
`A S = ∑_{T ⊆ S} required T · Z (S \ T)` (`Connected.separate`). Proved here:
* `required_formula`, `required_unique`: any `r` with that identity equals `required Z A`.
* `required_add`, `required_self`, `cost_add_le`, `cost_self`: linearity; `Z` itself has
  required part `[T = ∅]`, so `cost Z (Z + N) δ ≤ 1 + cost Z N δ`.
* `required_hardcore`, `cost_le_hardcore` (**hard-core form**): if
  `A S = ∑_{ρ : F ρ ⊆ S} w ρ · Z (S \ F ρ)` for a finite family of required configurations
  `ρ` with footprints `F ρ`, then `required Z A T = ∑_{F ρ = T} w ρ` and
  `cost Z A δ ≤ ∑_ρ ‖w ρ‖ e^{δ |F ρ|}`.
* `toy_required`, `toy_cost` (**necessity**): for the free singleton gas
  `Z S = (1+λ)^{|S|}` and the constant function `A ≡ 1` (one configuration of empty footprint
  that does not absorb the gas), `required Z A T = (-λ)^{|T|}` and
  `cost Z A δ = (1 + |λ| e^δ)^n`. Bounds on the summands of `A` and `Z` therefore never bound
  `Connected.cost` by themselves: the identity of the hard-core form (W2), with exact
  footprint compatibility, is what makes the required part small.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altOpusPI.Decomp
open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
lemma required_formula (Z A : Finset ι → ℂ) (S : Finset ι) :
    Connected.required Z A S =
      A S - ∑ U ∈ S.ssubsets, Connected.required Z A U * Z (S \ U) := by
  unfold Connected.required
  rw [Finset.strongInductionOn_eq]
  refine congrArg (A S - ·) (sum_congr rfl fun U hU => ?_)
  rw [dif_pos (mem_ssubsets.mp hU)]

/-- **Uniqueness of the required decomposition.** -/
theorem required_unique (Z A r : Finset ι → ℂ) (hZ : Z ∅ = 1)
    (hr : ∀ S, A S = ∑ T ∈ S.powerset, r T * Z (S \ T)) (S : Finset ι) :
    Connected.required Z A S = r S := by
  induction S using Finset.strongInduction with
  | H S ih =>
    rw [required_formula, hr S, ← add_sum_erase _ _ (mem_powerset.mpr (Subset.refl S)),
      Finset.sdiff_self, hZ, mul_one]
    have hs : ∑ U ∈ S.ssubsets, Connected.required Z A U * Z (S \ U) =
        ∑ U ∈ S.powerset.erase S, r U * Z (S \ U) :=
      sum_congr rfl fun U hU => by rw [ih U (mem_ssubsets.mp hU)]
    rw [hs]
    ring

theorem required_add (Z A B : Finset ι → ℂ) (hZ : Z ∅ = 1) (S : Finset ι) :
    Connected.required Z (A + B) S = Connected.required Z A S + Connected.required Z B S := by
  refine required_unique Z (A + B) (fun T => Connected.required Z A T + Connected.required Z B T)
    hZ (fun S => ?_) S
  rw [Pi.add_apply, Connected.separate Z A hZ S, Connected.separate Z B hZ S,
    ← sum_add_distrib]
  exact sum_congr rfl fun T _ => by ring

theorem required_self (Z : Finset ι → ℂ) (hZ : Z ∅ = 1) (S : Finset ι) :
    Connected.required Z Z S = if S = ∅ then 1 else 0 := by
  refine required_unique Z Z (fun T => if T = ∅ then 1 else 0) hZ (fun S => ?_) S
  rw [sum_eq_single_of_mem ∅ (empty_mem_powerset S) (fun T _ hT => by simp [hT])]
  simp

theorem cost_add_le (Z A B : Finset ι → ℂ) (hZ : Z ∅ = 1) (δ : ℝ) :
    Connected.cost Z (A + B) δ ≤ Connected.cost Z A δ + Connected.cost Z B δ := by
  unfold Connected.cost
  rw [← sum_add_distrib]
  refine sum_le_sum fun T _ => ?_
  rw [required_add Z A B hZ T, ← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (Real.exp_pos _).le

theorem cost_self (Z : Finset ι → ℂ) (hZ : Z ∅ = 1) (δ : ℝ) : Connected.cost Z Z δ = 1 := by
  unfold Connected.cost
  simp_rw [required_self Z hZ]
  rw [sum_eq_single_of_mem ∅ (mem_univ _) (fun T _ hT => by simp [hT])]
  simp

/-- The background part costs exactly one. -/
theorem cost_background_le (Z N : Finset ι → ℂ) (hZ : Z ∅ = 1) (δ : ℝ) :
    Connected.cost Z (Z + N) δ ≤ 1 + Connected.cost Z N δ := by
  have h := cost_add_le Z Z N hZ δ
  rwa [cost_self Z hZ] at h

section HardCore
variable {R : Type} (s : Finset R) (F : R → Finset ι) (w : R → ℂ) (Z A : Finset ι → ℂ)

/-- The hard-core form of a restricted sum: required configurations `ρ ∈ s` with footprint
`F ρ`, each times the optional gas on the complement of its footprint. -/
def HardCoreForm : Prop :=
  ∀ S, A S = ∑ ρ ∈ s.filter (fun ρ => F ρ ⊆ S), w ρ * Z (S \ F ρ)

variable {s F w Z A}

theorem required_hardcore (hZ : Z ∅ = 1) (hA : HardCoreForm s F w Z A) (T : Finset ι) :
    Connected.required Z A T = ∑ ρ ∈ s.filter (fun ρ => F ρ = T), w ρ := by
  refine required_unique Z A (fun T => ∑ ρ ∈ s.filter (fun ρ => F ρ = T), w ρ) hZ
    (fun S => ?_) T
  rw [hA S]
  have hmaps : ∀ ρ ∈ s.filter (fun ρ => F ρ ⊆ S), F ρ ∈ S.powerset :=
    fun ρ hρ => mem_powerset.mpr (mem_filter.mp hρ).2
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun T hT => ?_
  rw [Finset.sum_mul]
  have hset : (s.filter (fun ρ => F ρ ⊆ S)).filter (fun ρ => F ρ = T) =
      s.filter (fun ρ => F ρ = T) := by
    ext ρ
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩
      exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨⟨h1, h3 ▸ mem_powerset.mp hT⟩, h3⟩
  rw [hset]
  exact sum_congr rfl fun ρ hρ => by rw [(mem_filter.mp hρ).2]

/-- **The cost of a hard-core restricted sum** is at most the absolute sum of its required
configurations, each with its footprint price. -/
theorem cost_le_hardcore (hZ : Z ∅ = 1) (hA : HardCoreForm s F w Z A) (δ : ℝ) :
    Connected.cost Z A δ ≤ ∑ ρ ∈ s, ‖w ρ‖ * Real.exp (δ * ((F ρ).card : ℝ)) := by
  unfold Connected.cost
  simp_rw [required_hardcore hZ hA]
  calc ∑ T : Finset ι, ‖∑ ρ ∈ s.filter (fun ρ => F ρ = T), w ρ‖ * Real.exp (δ * (T.card : ℝ))
      ≤ ∑ T : Finset ι, ∑ ρ ∈ s.filter (fun ρ => F ρ = T),
          ‖w ρ‖ * Real.exp (δ * ((F ρ).card : ℝ)) := by
        refine sum_le_sum fun T _ => ?_
        calc ‖∑ ρ ∈ s.filter (fun ρ => F ρ = T), w ρ‖ * Real.exp (δ * (T.card : ℝ))
            ≤ (∑ ρ ∈ s.filter (fun ρ => F ρ = T), ‖w ρ‖) * Real.exp (δ * (T.card : ℝ)) :=
              mul_le_mul_of_nonneg_right (norm_sum_le _ _) (Real.exp_pos _).le
          _ = ∑ ρ ∈ s.filter (fun ρ => F ρ = T), ‖w ρ‖ * Real.exp (δ * (T.card : ℝ)) :=
              Finset.sum_mul _ _ _
          _ = _ := sum_congr rfl fun ρ hρ => by rw [(mem_filter.mp hρ).2]
    _ = ∑ ρ ∈ s, ‖w ρ‖ * Real.exp (δ * ((F ρ).card : ℝ)) :=
        Finset.sum_fiberwise s F (fun ρ => ‖w ρ‖ * Real.exp (δ * ((F ρ).card : ℝ)))

end HardCore

/-! ## Necessity: a configuration that does not absorb the gas -/

section Toy
variable (n : ℕ) (lam : ℂ)

/-- The free singleton gas with activity `λ` at every site. -/
def toyGas (S : Finset (Fin n)) : ℂ := (1 + lam) ^ S.card

theorem toy_required (T : Finset (Fin n)) :
    Connected.required (toyGas n lam) (fun _ => 1) T = (-lam) ^ T.card := by
  refine required_unique _ _ (fun T => (-lam) ^ T.card) (by simp [toyGas]) (fun S => ?_) T
  have h := Finset.sum_pow_mul_eq_add_pow (-lam) (1 + lam) S
  rw [show -lam + (1 + lam) = 1 by ring, one_pow] at h
  rw [← h]
  refine sum_congr rfl fun T hT => ?_
  rw [toyGas, card_sdiff_of_subset (mem_powerset.mp hT)]

/-- **The cost of the toy is exponential in the number of sites.** -/
theorem toy_cost (δ : ℝ) :
    Connected.cost (toyGas n lam) (fun _ => 1) δ = (1 + ‖lam‖ * Real.exp δ) ^ n := by
  unfold Connected.cost
  simp_rw [toy_required, norm_pow, norm_neg]
  have h := Finset.sum_pow_mul_eq_add_pow (‖lam‖ * Real.exp δ) 1 (univ : Finset (Fin n))
  simp only [one_pow, mul_one, card_univ, Fintype.card_fin, powerset_univ] at h
  rw [add_comm, ← h]
  refine sum_congr rfl fun T _ => ?_
  rw [mul_pow, mul_comm δ, Real.exp_nat_mul]

end Toy

end CritFPTAS.CA1V2J.P16.altOpusPI.Decomp
end
