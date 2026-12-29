import CritFPTAS.MSATabDefs

/-! Node `covIso_append` (`MSATabNodes.lean`), proof. -/

namespace CritFPTAS.MSATab

variable {V : Type} [DecidableEq V] {d : ℕ}

theorem covIso_append_proof (P : DirectedProblem V d) {𝔗₁ 𝔗₁' 𝔗₂ 𝔗₂' : PublicTable V d}
    (h₁ : CovIso P 𝔗₁ 𝔗₁') (h₂ : CovIso P 𝔗₂ 𝔗₂') :
    CovIso P (𝔗₁.append 𝔗₂) (𝔗₁'.append 𝔗₂') := by
  obtain ⟨σ₁, h₁⟩ := h₁
  obtain ⟨σ₂, h₂⟩ := h₂
  set σ : Fin (𝔗₁'.k + 𝔗₂'.k) ≃ Fin (𝔗₁.k + 𝔗₂.k) :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr σ₁ σ₂).trans finSumFinEquiv) with hσ
  refine ⟨σ, fun t p c ℓ hc i => ?_⟩
  change Fin (𝔗₁'.k + 𝔗₂'.k) at i
  induction i using Fin.addCases with
  | left j =>
    have e : σ (Fin.castAdd 𝔗₂'.k j) = Fin.castAdd 𝔗₂.k (σ₁ j) := by simp [hσ]
    have key : ∀ i₀ : Fin (𝔗₁.k + 𝔗₂.k), i₀ = Fin.castAdd 𝔗₂.k (σ₁ j) →
        TrialIso (Fin.append 𝔗₁.supp 𝔗₂.supp i₀ t p c ℓ)
          (Fin.append 𝔗₁'.supp 𝔗₂'.supp (Fin.castAdd 𝔗₂'.k j) t p c ℓ)
          (Fin.append 𝔗₁.law 𝔗₂.law i₀ t p c ℓ)
          (Fin.append 𝔗₁'.law 𝔗₂'.law (Fin.castAdd 𝔗₂'.k j) t p c ℓ) := by
      rintro _ rfl
      simpa using h₁ t p c ℓ hc j
    exact key _ e
  | right j =>
    have e : σ (Fin.natAdd 𝔗₁'.k j) = Fin.natAdd 𝔗₁.k (σ₂ j) := by simp [hσ]
    have key : ∀ i₀ : Fin (𝔗₁.k + 𝔗₂.k), i₀ = Fin.natAdd 𝔗₁.k (σ₂ j) →
        TrialIso (Fin.append 𝔗₁.supp 𝔗₂.supp i₀ t p c ℓ)
          (Fin.append 𝔗₁'.supp 𝔗₂'.supp (Fin.natAdd 𝔗₁'.k j) t p c ℓ)
          (Fin.append 𝔗₁.law 𝔗₂.law i₀ t p c ℓ)
          (Fin.append 𝔗₁'.law 𝔗₂'.law (Fin.natAdd 𝔗₁'.k j) t p c ℓ) := by
      rintro _ rfl
      simpa using h₂ t p c ℓ hc j
    exact key _ e

end CritFPTAS.MSATab
