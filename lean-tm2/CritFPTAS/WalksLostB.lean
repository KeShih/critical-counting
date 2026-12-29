import CritFPTAS.WalksLost

/-!
# Reduction of eq. `lostflow` to Lemma `lem:goodrows`
-/

namespace CritFPTAS
namespace Walks

open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {d : ℕ} (σ : SlotLabel G d) (a : V)

/-- Reversibility: `walkP t v w = walkP t w v`. -/
lemma walkP_symm (t : ℕ) (v w : V) : walkP σ t v w = walkP σ t w v := by
  unfold walkP
  by_cases h : t = 0
  · rw [if_pos h, if_pos h]
    by_cases hvw : v = w
    · subst hvw; rfl
    · rw [if_neg hvw, if_neg (Ne.symm hvw)]
  · rw [if_neg h, if_neg h]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    have := congrFun (congrFun (KK_transpose σ t) p) q
    rw [Matrix.transpose_apply] at this; exact this.symm

lemma Wmat_symm (D₀ k : ℕ) (v w : V) : Wmat σ D₀ k v w = Wmat σ D₀ k w v := by
  unfold Wmat; exact Finset.sum_congr rfl fun t _ => walkP_symm σ t v w

lemma Wmat_nonneg (hd : 1 ≤ d) (D₀ k : ℕ) (v w : V) : 0 ≤ Wmat σ D₀ k v w := by
  unfold Wmat
  refine Finset.sum_nonneg fun t _ => ?_
  unfold walkP
  split_ifs
  · norm_num
  · norm_num
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun p _ =>
      KK_nonneg σ hd t p q)

/-- Non-retained display mass at `v`: `N(v) = Pr(v ∈ P, v ∉ F_{R(v)}(P))`. -/
noncomputable def lostMass (K₀ : ℝ) (D₀ : ℕ) (v : V) : ℝ := by
  classical exact ∑ l ∈ liveSet G a, disp G d l *
    (if v ∈ l ∧ v ∉ Fset σ a K₀ D₀ (scaleIdx (visit G d a v)) l then 1 else 0)

variable (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
include hd hdeg

/-- `⟨g - Σ_R g̃_R, g⟩ ≤ (d+1) Σ_v h(v) N(v)`. -/
lemma lost_le_mass (K₀ : ℝ) (D₀ : ℕ) :
    (gvec σ a - fun q => ∑ k ∈ scaleSet G d a, gtil σ a K₀ D₀ k q) ⬝ᵥ gvec σ a ≤
      ((d : ℝ) + 1) * ∑ v, visit G d a v * lostMass σ a K₀ D₀ v := by
  classical
  rw [← sum_ports (d := d) (F := fun v => visit G d a v * lostMass σ a K₀ D₀ v)]
  refine Finset.sum_le_sum fun q _ => ?_
  simp only [Pi.sub_apply]
  have hg0 := gvec_nonneg σ a q
  have hgh := gvec_le_visit σ a q
  have hdiff0 : 0 ≤ gvec σ a q - ∑ k ∈ scaleSet G d a, gtil σ a K₀ D₀ k q := by
    linarith [sum_gtil_le σ a hd hdeg K₀ D₀ (scaleSet G d a) q]
  by_cases h0 : visit G d a q.1 = 0
  · have : gvec σ a q = 0 := le_antisymm (h0 ▸ hgh) hg0
    rw [this, mul_zero, h0, zero_mul]
  have hpos : 0 < visit G d a q.1 := lt_of_le_of_ne (visit_nonneg G d a _) (Ne.symm h0)
  set c := scaleIdx (visit G d a q.1)
  have hc : c ∈ scaleSet G d a :=
    Finset.mem_image.2 ⟨q.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, hpos⟩, rfl⟩
  have hsum : ∑ k ∈ scaleSet G d a, gtil σ a K₀ D₀ k q = gtil σ a K₀ D₀ c q :=
    Finset.sum_eq_single_of_mem _ hc (fun k _ hk => gtil_eq_zero_of_class σ a hd hdeg (Ne.symm hk))
  rw [hsum]
  have hdiff : gvec σ a q - gtil σ a K₀ D₀ c q ≤ lostMass σ a K₀ D₀ q.1 := by
    rw [gvec_eq_disp, gtil, lostMass, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun l hl => ?_
    have hD := disp_nonneg a hd hdeg hl
    rw [← mul_sub]
    apply mul_le_mul_of_nonneg_left _ hD
    unfold bP
    by_cases hA : allowedIn σ l q
    · have hql : q.1 ∈ l := by
        obtain ⟨τ, hs, hh, -⟩ := hA; exact hs.subset (List.mem_of_mem_head? hh)
      by_cases hF : q.1 ∈ Fset σ a K₀ D₀ c l
      · rw [if_pos hA, if_pos ⟨hF, hA⟩, if_neg (fun h => h.2 hF)]; norm_num
      · rw [if_pos hA, if_neg (fun h => hF h.1), if_pos ⟨hql, hF⟩]; norm_num
    · rw [if_neg hA, if_neg (fun h => hA h.2)]; split_ifs <;> norm_num
  have hM0 : 0 ≤ lostMass σ a K₀ D₀ q.1 := by
    unfold lostMass
    exact Finset.sum_nonneg fun l hl => mul_nonneg (disp_nonneg a hd hdeg hl) (by split_ifs <;> norm_num)
  calc (gvec σ a q - gtil σ a K₀ D₀ c q) * gvec σ a q
      ≤ lostMass σ a K₀ D₀ q.1 * visit G d a q.1 :=
        mul_le_mul hdiff hgh hg0 hM0
    _ = visit G d a q.1 * lostMass σ a K₀ D₀ q.1 := mul_comm _ _

end Walks
end CritFPTAS
