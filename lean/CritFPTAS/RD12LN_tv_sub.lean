import CritFPTAS.RD12LDefs

/-!
# RD12 node `tv_sub`: proof (`RD12LN_tv_sub`, sorry-free)

Frozen statement: `RD12LNodes.lean` (`CritFPTAS.RD12L.N.tv_sub`); design log `reports/RD12-design.md` §4.
-/

namespace CritFPTAS.RD12L.N

open Finset CritFPTAS.Probe2A6A4

/-- The skeleton-and-description tuple of `r` stretch words (`readout.md:29`; probe `tvImpl`). -/
abbrev TvTup (Desc : Type) (r : ℕ) :=
  Σ _ : (Fin (r + 1) → ℕ) × (Fin (r + 1) → ℕ) × (Fin r → ℕ), (Fin (r + 1) → Desc)

/-- N-TVSUB proof: injective reindexing into the skeleton enumeration of `tvImpl` (`readout.md:39`). -/
theorem tv_sub_proof : SumLeTvStmt := by
  intro Side Desc RA L M k l G Hs hHs
  classical
  let σ : Side × TermData Desc → Side × (Σ r : ℕ, TvTup Desc r) :=
    fun h => (h.1, ⟨h.2.r, ⟨(h.2.kk, h.2.ll, h.2.gg), h.2.τ⟩⟩)
  let g : Side × (Σ r : ℕ, TvTup Desc r) → ℝ :=
    fun y => ‖termWt M y.1 ⟨y.2.1, y.2.2.1.1, y.2.2.1.2.1, y.2.2.1.2.2, y.2.2.2⟩‖
  let X : ∀ r : ℕ, Finset ((Fin (r + 1) → ℕ) × (Fin (r + 1) → ℕ) × (Fin r → ℕ)) := fun r =>
    (Fintype.piFinset (fun _ : Fin (r + 1) => Ico 1 (k + 1)) ×ˢ
      Fintype.piFinset (fun _ : Fin (r + 1) => range (l + 1)) ×ˢ
        Fintype.piFinset (fun _ : Fin r => Ico 1 (G + 1))).filter
      (fun x => ∑ a, x.1 a = k ∧ ∑ a, x.2.1 a = l ∧ ∑ b, x.2.2 b = G)
  let T : Finset (Side × (Σ r : ℕ, TvTup Desc r)) :=
    M.sides ×ˢ (range k).sigma (fun r => (X r).sigma
      (fun x => Fintype.piFinset (fun a : Fin (r + 1) => M.descs (x.1 a) (x.2.1 a))))
  -- injectivity of the reindexing
  have hinj : Set.InjOn σ ↑Hs := by
    rintro ⟨s, ⟨r, kk, ll, gg, τ⟩⟩ _ ⟨s', ⟨r', kk', ll', gg', τ'⟩⟩ _ h
    simp only [σ, Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
    have h' := eq_of_heq h
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h'
    simp only [Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl, rfl⟩ := h1
    have := eq_of_heq h2
    subst this
    rfl
  -- membership of the image in the enumeration
  have hsub : Hs.image σ ⊆ T := by
    intro y hy
    obtain ⟨⟨s, ⟨r, kk, ll, gg, τ⟩⟩, hh, rfl⟩ := mem_image.1 hy
    obtain ⟨hs, hkk, hgg, hk, hl, hG, hτ⟩ := hHs _ hh
    simp only at hs hkk hgg hk hl hG hτ
    have hkle : ∀ a, kk a ≤ k := fun a => hk ▸ single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ a)
    have hlle : ∀ a, ll a ≤ l := fun a => hl ▸ single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ a)
    have hgle : ∀ b, gg b ≤ G := fun b => hG ▸ single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ b)
    have hr : r < k := by
      have : ∑ _a : Fin (r + 1), (1 : ℕ) ≤ ∑ a, kk a := sum_le_sum fun a _ => hkk a
      simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at this
      omega
    simp only [T, X, σ, mem_product, mem_sigma, mem_range, mem_filter, Fintype.mem_piFinset,
      mem_Ico]
    exact ⟨hs, hr, ⟨⟨fun a => ⟨hkk a, Nat.lt_succ_of_le (hkle a)⟩,
      fun a => Nat.lt_succ_of_le (hlle a), fun b => ⟨hgg b, Nat.lt_succ_of_le (hgle b)⟩⟩,
      hk, hl, hG⟩, hτ⟩
  -- the enumeration is `tvImpl`
  have hT : ∑ y ∈ T, g y = tvImpl M k l G := by
    simp only [T, X, g, sum_product, sum_sigma, sum_filter, tvImpl]
  calc ∑ h ∈ Hs, ‖termWt M h.1 h.2‖ = ∑ y ∈ Hs.image σ, g y := by
        rw [sum_image hinj]
    _ ≤ ∑ y ∈ T, g y := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => norm_nonneg _
    _ = tvImpl M k l G := hT

end CritFPTAS.RD12L.N
