import CriticalCounting.Walks.Prop31.Final.Norm

/-!
# Walks Prop 3.1, lane L18 (Final): Proposition 6.1 from its unit-input form

Paper (§6, Proposition 6.1; B4 §6 "Normalise `‖u‖ = 1`"). L6's `Prop61 d` with the conclusion of
`Prop61At` required only for inputs with `nrm2 u = 1` (`Prop61Unit d`) implies `Prop61 d`, by the
homogeneity of (eq:one) (`Final.oneWord_le_of_unit`).

## Main statements
* `Prop61Unit d` (the unit-input statement, quantifiers verbatim from `Lift.Prop61`).
* **`prop61_of_unit`**: `Prop61Unit d → Lift.Prop61 d`.
-/

noncomputable section

open Finset

namespace CriticalCounting.Walks.Prop31.Final

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale

/-- **Proposition 6.1 for unit inputs**: `Lift.Prop61` with `Prop61At`'s conclusion only for
`nrm2 u = 1`. -/
def Prop61Unit (d : ℕ) : Prop :=
  ∃ (c₀ : ℝ) (K₀ : ℕ), ∀ (cS : ℝ) (KS : ℕ), c₀ ≤ cS → K₀ ≤ KS →
  ∃ (CP : ℝ) (C₁ Cβ Cα : ℕ),
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (P : PortNumbering G d), PortInj P →
    ∀ (Sst : Finset V) (L : ℕ), CP + Real.log ((Fintype.card V : ℝ) + 2) ≤ L →
    ∀ (m : ℕ), m ≤ 2 * (Fintype.card V + 2) →
    ∀ (ℓ : Fin m → ℕ) (σ : Fin m → Dart V d) (q : Fin m → V)
      (ρ : Anova.PW (fun j => Word d (ℓ j))),
      (∀ j, P.nbr (σ j).1 (σ j).2 = some (q j)) → (∀ j, 1 ≤ ℓ j) →
      (∀ j v, ρ.p j v ≠ 0 → (σ j).1 ∈ Sst ∧ (σ j).1 ≠ q j ∧
          (P.runF ⟨Sst.erase (q j), (σ j).1, (σ j).2⟩ (ℓ j) v).isSome) →
      (∀ j v, ρ.p j v ≤ Real.exp (2 * (L : ℝ) ^ 2) * ((d : ℝ)⁻¹) ^ (ℓ j)) →
      (∀ j v, ρ.p j v ≠ 0 → AccLe G d Sst
        (Geom.nbW G (Geom.nomPath P (σ j).1 (σ j).2 (q j) (ℓ j) v)) (cS * (L : ℝ) ^ KS)) →
      AccLe G d Sst (fun z => ∑ j, ∑ v, ρ.p j v *
        Geom.nbW G (Geom.nomPath P (σ j).1 (σ j).2 (q j) (ℓ j) v) z) (cS * (L : ℝ) ^ KS) →
      ∀ s, s ≤ L → ∀ Vb : ℝ, cS * (L : ℝ) ^ KS ≤ Vb →
        Vb ≤ 2000 * ((L : ℝ) + 2) * (cS * (L : ℝ) ^ KS) →
      ∀ β : ℝ, 0 < β → β ≤ ((L : ℝ) ^ Cβ)⁻¹ → ∀ α : ℝ, 0 < α → α ≤ (β / L) ^ Cα →
        (sysOf P Sst ℓ σ q ρ).Trial α (cS * (L : ℝ) ^ KS) s Vb β →
        ∀ st D, (sysOf P Sst ℓ σ q ρ).Adm st D → (sysOf P Sst ℓ σ q ρ).Cst D Vb →
        ∀ σs u, nrm2 (rhoS ρ) s u = 1 →
          (sysOf P Sst ℓ σ q ρ).oneWord α s σs st D u ≤ (L : ℝ) ^ C₁

/-- **Proposition 6.1 from its unit-input form.** -/
theorem prop61_of_unit {d : ℕ} (h : Prop61Unit d) : Prop61 d := by
  obtain ⟨c₀, K₀, h⟩ := h
  refine ⟨c₀, K₀, fun cS KS hcS hKS => ?_⟩
  obtain ⟨CP, C₁, Cβ, Cα, h⟩ := h cS KS hcS hKS
  refine ⟨CP, C₁, Cβ, Cα, ?_⟩
  intro V _ _ G _ P hinj Sst L hL m hm ℓ σ q ρ hq hℓ hW3 hdens hW1 hW2
  intro s hs Vb hVb1 hVb2 β hβ0 hβ α hα0 hα hT st D hA hC σs u
  have hρ : ∀ j ω, 0 < (sysOf P Sst ℓ σ q ρ).ρ j ω := rhoS_pos ρ
  exact oneWord_le_of_unit (sysOf P Sst ℓ σ q ρ) hρ hα0 s σs st D
    (fun u hu => h V G P hinj Sst L hL m hm ℓ σ q ρ hq hℓ hW3 hdens hW1 hW2 s hs Vb hVb1 hVb2
      β hβ0 hβ α hα0 hα hT st D hA hC σs u hu) u

end CriticalCounting.Walks.Prop31.Final
