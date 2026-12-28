import CritFPTAS.RD12LDefs

/-!
# RD12 node `w3_price`: proof (`RD12LN_w3_price`, sorry-free)

Frozen statement: `RD12LNodes.lean` (`CritFPTAS.RD12L.N.w3_price`); design log `reports/RD12-design.md` §4.
-/

namespace CritFPTAS.RD12L.N

open Finset CritFPTAS.Probe2A6A4

open CritFPTAS.SC.Phi CritFPTAS.SC.Words in
/-- N-W3 proof: fibre the description sum over final records (`words.md:27–30`; `SCWordsNodes.lean:493`). -/
theorem w3_price_proof : W3PriceStmt := by
  intro d g c₁ hd hW
  obtain ⟨K, hK, H⟩ := hW
  refine ⟨K, hK, fun ηW hη hη1 Ko Kst Krun hKo hKst hKrun Desc enc descs w hmem hk4 k' l' => ?_⟩
  classical
  obtain ⟨H1, -⟩ := H ηW hη hη1 Ko Kst Krun hKo hKst hKrun k' l'
  let cf : WWord d → ℝ := fun D => ∑ δ ∈ (descs k' l').filter (fun δ => enc δ = D), ‖w k' l' δ‖
  have hcf0 : ∀ D, 0 ≤ cf D := fun D => sum_nonneg fun _ _ => norm_nonneg _
  have hcf : ∀ D ∈ descSet (d := d) g c₁ k' l',
      |cf D| ≤ Ko ^ k' * Kst ^ D.stg * Krun ^ D.rn * thetaW d ^ D.l := by
    intro D hD
    rw [abs_of_nonneg (hcf0 D)]
    exact hk4 k' l' D hD
  have hF : (↑((descs k' l').image enc) : Set (WWord d)) ⊆ descSet (d := d) g c₁ k' l' := by
    intro D hD
    obtain ⟨δ, hδ, rfl⟩ := mem_image.1 hD
    exact hmem k' l' δ hδ
  have hsum : ∑ δ ∈ descs k' l', ‖w k' l' δ‖ = ∑ D ∈ (descs k' l').image enc, |cf D| := by
    rw [← sum_fiberwise_of_maps_to (g := enc) (t := (descs k' l').image enc)
      (fun δ hδ => mem_image_of_mem enc hδ)]
    refine sum_congr rfl fun D _ => ?_
    rw [abs_of_nonneg (hcf0 D)]
  rw [hsum]
  refine (H1 cf hcf _ hF).trans ?_
  set X := Ko * Kst ^ 2 * Krun ^ 4 with hX
  have hX0 : 0 ≤ X := by positivity
  have hmx : 1 ≤ max 1 X := le_max_left _ _
  have hXk : X ^ k' ≤ (max 1 X) ^ (1 + k') :=
    (pow_le_pow_left₀ hX0 (le_max_right _ _) k').trans (pow_le_pow_right₀ hmx (by omega))
  have hKη : 0 ≤ K / ηW ^ 5 := by positivity
  have hθ : 0 ≤ thetaW d := (thetaW_pos hd).le
  unfold w3CW
  calc (K / ηW ^ 5) ^ (1 + k') * Real.exp (ηW * l') * (X ^ k' * thetaW d ^ l')
      ≤ (K / ηW ^ 5) ^ (1 + k') * Real.exp (ηW * l') * ((max 1 X) ^ (1 + k') * thetaW d ^ l') := by
        gcongr
    _ = (K / ηW ^ 5 * max 1 X) ^ (1 + k') * Real.exp (ηW * l') * thetaW d ^ l' := by
        rw [mul_pow]; ring

end CritFPTAS.RD12L.N
