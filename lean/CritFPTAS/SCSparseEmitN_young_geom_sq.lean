import CritFPTAS.SCSparseEmitDefs

/-!
# SPARSE-EMIT node [YOUNG-GEOM-SQ] `young_geom_sq` (PROVED)

Proves `YoungGeomSqStmt` (`SCSparseEmitDefs.lean`, `proof/sparse.md:259`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCSparseEmit
namespace N

open Finset

/-- Square-sum Young inequality `Σ_l (Σ_k p^k C_{l+k})² ≤ (1−p)⁻² Σ_l C_l²` (`proof/sparse.md:259`). -/
theorem young_geom_sq_proof : YoungGeomSqStmt := by
  intro t p C hp0 hp1 hC
  have h1p : 0 < 1 - p := by linarith
  have hgeom : ∀ m : ℕ, ∑ k ∈ range m, p ^ k ≤ (1 - p)⁻¹ := by
    intro m
    have hmul : (∑ k ∈ range m, p ^ k) * (1 - p) = 1 - p ^ m := by
      have := geom_sum_mul_neg p m
      linarith
    have hle1 : (∑ k ∈ range m, p ^ k) * (1 - p) ≤ 1 := by
      rw [hmul]; linarith [pow_nonneg hp0 m]
    calc ∑ k ∈ range m, p ^ k
        = ((∑ k ∈ range m, p ^ k) * (1 - p)) * (1 - p)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ h1p.ne', mul_one]
      _ ≤ 1 * (1 - p)⁻¹ := mul_le_mul_of_nonneg_right hle1 (inv_nonneg.2 h1p.le)
      _ = (1 - p)⁻¹ := one_mul _
  have hstep : ∀ l ∈ range t,
      (∑ k ∈ range (t - l), p ^ k * C (l + k)) ^ 2 ≤
        (1 - p)⁻¹ * ∑ k ∈ range (t - l), p ^ k * C (l + k) ^ 2 := by
    intro l _
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (range (t - l))
      (fun k => Real.sqrt (p ^ k)) (fun k => Real.sqrt (p ^ k) * C (l + k))
    have hL : ∑ k ∈ range (t - l), Real.sqrt (p ^ k) * (Real.sqrt (p ^ k) * C (l + k)) =
        ∑ k ∈ range (t - l), p ^ k * C (l + k) :=
      Finset.sum_congr rfl fun k _ => by
        rw [← mul_assoc, Real.mul_self_sqrt (pow_nonneg hp0 k)]
    have hR1 : ∑ k ∈ range (t - l), Real.sqrt (p ^ k) ^ 2 = ∑ k ∈ range (t - l), p ^ k :=
      Finset.sum_congr rfl fun k _ => Real.sq_sqrt (pow_nonneg hp0 k)
    have hR2 : ∑ k ∈ range (t - l), (Real.sqrt (p ^ k) * C (l + k)) ^ 2 =
        ∑ k ∈ range (t - l), p ^ k * C (l + k) ^ 2 :=
      Finset.sum_congr rfl fun k _ => by rw [mul_pow, Real.sq_sqrt (pow_nonneg hp0 k)]
    rw [hL, hR1, hR2] at hcs
    have hnn : 0 ≤ ∑ k ∈ range (t - l), p ^ k * C (l + k) ^ 2 :=
      Finset.sum_nonneg fun k _ => mul_nonneg (pow_nonneg hp0 k) (sq_nonneg _)
    exact hcs.trans (mul_le_mul_of_nonneg_right (hgeom (t - l)) hnn)
  have hdouble : ∑ l ∈ range t, ∑ k ∈ range (t - l), p ^ k * C (l + k) ^ 2 ≤
      (1 - p)⁻¹ * ∑ m ∈ range t, C m ^ 2 := by
    have hrew : ∑ l ∈ range t, ∑ k ∈ range (t - l), p ^ k * C (l + k) ^ 2 =
        ∑ l ∈ range t, ∑ m ∈ range t, if l ≤ m then p ^ (m - l) * C m ^ 2 else 0 := by
      refine Finset.sum_congr rfl fun l hl => ?_
      have hlt : l < t := mem_range.1 hl
      rw [← Finset.sum_filter]
      refine Finset.sum_nbij (fun k => l + k) ?_ ?_ ?_ ?_
      · intro k hk
        rw [mem_range] at hk
        exact mem_filter.2 ⟨mem_range.2 (by omega), by omega⟩
      · intro a _ b _ hab
        dsimp only at hab; omega
      · intro m hm
        simp only [mem_coe, mem_filter, mem_range] at hm
        exact ⟨m - l, mem_coe.2 (mem_range.2 (by omega)), by dsimp only; omega⟩
      · intro k _; simp
    rw [hrew, Finset.sum_comm]
    calc ∑ m ∈ range t, ∑ l ∈ range t, (if l ≤ m then p ^ (m - l) * C m ^ 2 else 0)
        ≤ ∑ m ∈ range t, (1 - p)⁻¹ * C m ^ 2 := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hmt : m < t := mem_range.1 hm
          rw [← Finset.sum_filter]
          have hfilt : (range t).filter (fun l => l ≤ m) = range (m + 1) := by
            ext l; simp only [mem_filter, mem_range]; omega
          rw [hfilt, ← Finset.sum_mul]
          have hrev : ∑ l ∈ range (m + 1), p ^ (m - l) = ∑ k ∈ range (m + 1), p ^ k := by
            refine Finset.sum_nbij (fun l => m - l) ?_ ?_ ?_ ?_
            · intro l hl; rw [mem_range] at hl ⊢; omega
            · intro a ha b hb hab
              simp only [mem_coe, mem_range] at ha hb
              dsimp only at hab; omega
            · intro k hk
              simp only [mem_coe, mem_range] at hk
              exact ⟨m - k, mem_coe.2 (mem_range.2 (by omega)), by dsimp only; omega⟩
            · intro l _; rfl
          rw [hrev]
          exact mul_le_mul_of_nonneg_right (hgeom (m + 1)) (sq_nonneg _)
      _ = (1 - p)⁻¹ * ∑ m ∈ range t, C m ^ 2 := (Finset.mul_sum _ _ _).symm
  calc ∑ l ∈ range t, (∑ k ∈ range (t - l), p ^ k * C (l + k)) ^ 2
      ≤ ∑ l ∈ range t, (1 - p)⁻¹ * ∑ k ∈ range (t - l), p ^ k * C (l + k) ^ 2 :=
        Finset.sum_le_sum hstep
    _ = (1 - p)⁻¹ * ∑ l ∈ range t, ∑ k ∈ range (t - l), p ^ k * C (l + k) ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (1 - p)⁻¹ * ((1 - p)⁻¹ * ∑ l ∈ range t, C l ^ 2) :=
        mul_le_mul_of_nonneg_left hdouble (inv_nonneg.2 h1p.le)
    _ = (1 - p)⁻¹ ^ 2 * ∑ l ∈ range t, C l ^ 2 := by ring

end N
end SCSparseEmit
end CritFPTAS
