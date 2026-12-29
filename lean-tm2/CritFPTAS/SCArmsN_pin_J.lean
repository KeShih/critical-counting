import CritFPTAS.SCArmsDefsNodes

/-!
# SC-ARMS node [PIN-J] `pin_J`: proof (`pin_J_proof`, the frozen type `PinJStmt`)

sparse.md:15: "Given the spins `ω` on `D`, denote the remaining graph by `J`, deleting zero activities and
all forced sites. Observed or forced spins have their fixed values." The pinning (Markov) property of the
hard-core law: the configurations agreeing with `I` on `D` are `ω ∪ K'` with `K'` independent in `J`
(`ω = I ∩ D`), up to configurations of zero weight (a vertex of zero activity), so the conditional
occupancy at `v ∈ J` is the hard-core occupancy on `J`. Imports only the sorry-free `SCArmsDefsNodes`.
-/

noncomputable section

namespace CritFPTAS
namespace SCArms

open Finset SCClock SCObs

/-- **[PIN-J] proved** (the frozen type `PinJStmt`). -/
theorem pin_J_proof : PinJStmt := by
  intro V _ _ H _ act hact D I hI hpos v hv
  classical
  have hIi := (mem_indepSets.1 hI).2
  -- `J` avoids `D` and the neighbours of `I ∩ D`
  have hJD : ∀ y ∈ jSet H act D I, y ∉ D := fun y hy => (mem_filter.1 hy).2.1
  have hJact : ∀ y ∈ jSet H act D I, act y ≠ 0 := fun y hy => (mem_filter.1 hy).2.2.1
  have hJadj : ∀ y ∈ jSet H act D I, ∀ z ∈ D, z ∈ I → ¬ H.Adj y z :=
    fun y hy => (mem_filter.1 hy).2.2.2
  have hdisj : ∀ K' ∈ indepSets H (jSet H act D I), Disjoint (I ∩ D) K' := by
    intro K' hK'
    rw [disjoint_left]
    intro x hx hxK
    exact hJD x ((mem_indepSets.1 hK').1 hxK) (mem_inter.1 hx).2
  have key : ∀ f : Finset V → ℝ,
      (∀ K' ∈ indepSets H (jSet H act D I), f (I ∩ D ∪ K') = f K') →
      ∑ K ∈ (indepSets H univ).filter (fun K => K ∩ D = I ∩ D), (∏ x ∈ K, act x) * f K =
        (∏ x ∈ I ∩ D, act x) *
          ∑ K' ∈ indepSets H (jSet H act D I), (∏ x ∈ K', act x) * f K' := by
    intro f hf
    have hsub : (indepSets H (jSet H act D I)).image (fun K' => I ∩ D ∪ K') ⊆
        (indepSets H univ).filter (fun K => K ∩ D = I ∩ D) := by
      intro K hK
      obtain ⟨K', hK', rfl⟩ := mem_image.1 hK
      have hK'J := (mem_indepSets.1 hK').1
      have hK'i := (mem_indepSets.1 hK').2
      refine mem_filter.2 ⟨mem_indepSets.2 ⟨subset_univ _, ?_⟩, ?_⟩
      · intro x hx y hy
        rcases mem_union.1 hx with hx | hx <;> rcases mem_union.1 hy with hy | hy
        · exact hIi x (mem_inter.1 hx).1 y (mem_inter.1 hy).1
        · exact fun h => hJadj y (hK'J hy) x (mem_inter.1 hx).2 (mem_inter.1 hx).1 h.symm
        · exact hJadj x (hK'J hx) y (mem_inter.1 hy).2 (mem_inter.1 hy).1
        · exact hK'i x hx y hy
      · ext x
        simp only [mem_inter, mem_union]
        constructor
        · rintro ⟨hx | hx, hxD⟩
          · exact hx
          · exact absurd hxD (hJD x (hK'J hx))
        · rintro ⟨hxI, hxD⟩
          exact ⟨Or.inl ⟨hxI, hxD⟩, hxD⟩
    have hzero : ∀ K ∈ (indepSets H univ).filter (fun K => K ∩ D = I ∩ D),
        K ∉ (indepSets H (jSet H act D I)).image (fun K' => I ∩ D ∪ K') →
          (∏ x ∈ K, act x) * f K = 0 := by
      intro K hK hKn
      obtain ⟨hKi, hKD⟩ := mem_filter.1 hK
      have hKind := (mem_indepSets.1 hKi).2
      by_contra hne
      have hprod : ∏ x ∈ K, act x ≠ 0 := fun h => hne (by rw [h, zero_mul])
      apply hKn
      refine mem_image.2 ⟨K \ D, mem_indepSets.2 ⟨?_, ?_⟩, ?_⟩
      · intro y hy
        obtain ⟨hyK, hyD⟩ := mem_sdiff.1 hy
        refine mem_filter.2 ⟨mem_univ _, hyD, fun h0 => hprod (prod_eq_zero hyK h0), ?_⟩
        intro z hzD hzI hadj
        have hzK : z ∈ K := by
          have : z ∈ I ∩ D := mem_inter.2 ⟨hzI, hzD⟩
          rw [← hKD] at this
          exact (mem_inter.1 this).1
        exact hKind y hyK z hzK hadj
      · intro x hx y hy
        exact hKind x (mem_sdiff.1 hx).1 y (mem_sdiff.1 hy).1
      · rw [← hKD]
        rw [union_comm]
        exact sdiff_union_inter K D
    rw [← sum_subset hsub hzero, sum_image]
    · rw [mul_sum]
      refine sum_congr rfl fun K' hK' => ?_
      rw [prod_union (hdisj K' hK'), hf K' hK']
      ring
    · intro K₁ h₁ K₂ h₂ heq
      have e₁ := union_sdiff_cancel_left (hdisj K₁ h₁)
      have e₂ := union_sdiff_cancel_left (hdisj K₂ h₂)
      simp only at heq
      rw [← e₁, ← e₂, heq]
  have hvD : v ∉ D := hJD v hv
  have hocc : ∀ K' ∈ indepSets H (jSet H act D I), occ v (I ∩ D ∪ K') = occ v K' := by
    intro K' _
    unfold occ
    have : v ∈ I ∩ D ∪ K' ↔ v ∈ K' := by
      simp only [mem_union, mem_inter]
      constructor
      · rintro (⟨-, h⟩ | h)
        · exact absurd h hvD
        · exact h
      · exact fun h => Or.inr h
    simp only [this]
  have hω : ∏ x ∈ I ∩ D, act x ≠ 0 := by
    rw [prod_ne_zero_iff]
    intro x hx h0
    exact hpos.ne' (prod_eq_zero (mem_inter.1 hx).1 h0)
  unfold condOcc hcOcc hcE Zw
  rw [key (occ v) hocc]
  have hden := key (fun _ => 1) (fun _ _ => rfl)
  simp only [mul_one] at hden
  rw [hden, mul_div_mul_left _ _ hω]

end SCArms
end CritFPTAS
