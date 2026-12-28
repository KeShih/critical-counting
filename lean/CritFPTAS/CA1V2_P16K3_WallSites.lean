import CritFPTAS.CA1V2_P16_alt_codex2
import CritFPTAS.CA1V2_P16_alt_agy_Sources

/-! # Sparse source counting inside an extended wall

Mark the at most 2k active positions. Summing over all subsets with a
fugacity δ keeps the growth per extra unit of span arbitrarily close to one.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Spread
open Finset AH ReadoutAsm CA2 D2 P16
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 600000
variable {d t R : ℕ}

def sourceRate (d : ℕ) : ℝ := 64 * 6^(d-1)

private theorem sourceRate_ge (d : ℕ) : 1 ≤ sourceRate d := by
  unfold sourceRate
  exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))

private theorem source_one (U : Finset ℕ) :
    ((D2.sources d t).toFinset.filter (fun s => D2.support R s = U)).card ≤
      (2 : ℝ) * sourceRate d ^ U.card := by
  let S := univ.filter fun j : Fin t => j.val ∈ U
  have hs : S.card ≤ U.card := card_le_card_of_injOn Fin.val
    (fun _ h => (mem_filter.mp h).2) (fun _ _ _ _ h => Fin.ext h)
  have hn := (altAgy.sources_supported_card_le (d := d) (t := t) R U).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by positivity) hs))
  have hsub : ((D2.sources d t).toFinset.filter (fun s => D2.support R s = U)) ⊆
      ((D2.sources d t).toFinset.filter fun s => D2.support R s ⊆ U) :=
    fun s h => mem_filter.mpr ⟨(mem_filter.mp h).1,((mem_filter.mp h).2).subset⟩
  unfold sourceRate
  exact_mod_cast (card_le_card hsub).trans hn

private theorem sparse_aux {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    {k n : ℕ} (hn : n ≤ 2*k) :
    2 * sourceRate d ^ n ≤ 2 * (sourceRate d / δ)^(2*k) * δ^n := by
  have hp : 1 ≤ sourceRate d / δ :=
    (le_div_iff₀ hδ).mpr (by rw [one_mul]; exact hδ'.trans (sourceRate_ge d))
  calc
    _ = 2 * (sourceRate d / δ)^n * δ^n := by rw [mul_assoc,← mul_pow,div_mul_cancel₀ _ hδ.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp hn) (by norm_num)) (by positivity)

/-- The count is uniform in the length of the underlying trajectory. -/
theorem source_sparse (hr : 1 ≤ R) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    {k : ℕ} (V : Finset ℕ) {A : Finset (Source d t)}
    (h : ∀ s ∈ A, s ∈ D2.sources d t ∧ altCodex2.degree R s ≤ k ∧ D2.support R s ⊆ V) :
    (A.card : ℝ) ≤ 2 * (sourceRate d / δ)^(2*k) * (1+δ)^V.card := by
  have hm : ∀ s ∈ A, D2.support R s ∈ V.powerset := fun s hs => mem_powerset.mpr (h s hs).2.2
  have ht : ∑ U ∈ V.powerset, δ ^ U.card = (1+δ)^V.card := by
    simpa using (prod_one_add (f := fun _ => δ) V).symm
  rw [← ht,mul_sum]
  have hc : (A.card : ℝ) = ∑ s ∈ A, (1:ℝ) := by simp
  rw [hc,← sum_fiberwise_of_maps_to (g := D2.support R) hm]
  apply sum_le_sum
  intro U _
  let B := A.filter (fun s => D2.support R s = U)
  by_cases hn : B.Nonempty
  · obtain ⟨s,hs⟩ := hn
    have hU : U.card ≤ 2*k := by
      obtain ⟨ha,hu⟩ := mem_filter.mp hs
      rw [← hu]
      exact (altCodex2.support_le hr (h s ha).1).trans (Nat.mul_le_mul_left _ (h s ha).2.1)
    have hsub : B ⊆ ((D2.sources d t).toFinset.filter (fun s => D2.support R s = U)) := by
      intro s hs
      obtain ⟨ha,hu⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨List.mem_toFinset.mpr (h s ha).1,hu⟩
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact (Nat.cast_le (α := ℝ) |>.mpr (card_le_card hsub)).trans
      ((source_one U).trans (sparse_aux hδ hδ' hU))
  · have he : B = ∅ := not_nonempty_iff_eq_empty.mp hn
    change (∑ _s ∈ B, (1:ℝ)) ≤ _
    rw [he,sum_empty]
    unfold sourceRate; positivity

/-- A wall of width W + T containing one permanent point has a sparse
source even when its continuation time T is unbounded. -/
theorem source_anchor (hr : 1 ≤ R) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    {k W T : ℕ} (P : Finset ℕ) {A : Finset (Source d t)}
    (h : ∀ s ∈ A, s ∈ D2.sources d t ∧ altCodex2.degree R s ≤ k ∧
      ∃ o ∈ P, D2.support R s ⊆ Icc (o-(W+T)) (o+(W+T))) :
    (A.card : ℝ) ≤ (P.card : ℝ) * (2 * (sourceRate d / δ)^(2*k) *
      (1+δ)^(2*W+1) * ((1+δ)^2)^T) := by
  let V := fun o => Icc (o-(W+T)) (o+(W+T))
  let B := fun o => A.filter fun s => D2.support R s ⊆ V o
  have hsub : A ⊆ P.biUnion B := by
    intro s hs
    obtain ⟨o,ho,hv⟩ := (h s hs).2.2
    exact mem_biUnion.mpr ⟨o,ho,mem_filter.mpr ⟨hs,hv⟩⟩
  refine (Nat.cast_le (α := ℝ) |>.mpr ((card_le_card hsub).trans (card_biUnion_le ..))).trans ?_
  rw [Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro o _
  have hm : (V o).card ≤ 2*W+1+2*T := by unfold V; rw [Nat.card_Icc]; omega
  refine (source_sparse hr hδ hδ' (k := k) (V o) (A := B o) ?_).trans ?_
  · intro s hs
    obtain ⟨ha,hu⟩ := mem_filter.mp hs
    exact ⟨(h s ha).1,(h s ha).2.1,hu⟩
  rw [mul_assoc _ ((1+δ)^(2*W+1)),← pow_mul,← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hm) (by unfold sourceRate; positivity)

end CritFPTAS.CA1V2J.P16.P16K3.Spread
end
