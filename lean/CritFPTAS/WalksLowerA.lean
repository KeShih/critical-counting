import CritFPTAS.WalksLower

/-!
# `g̃_R = E b_{P,R}` and its basic bounds (green.tex proof of `lem:lowerflow`)
-/

namespace CritFPTAS
namespace Walks

open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {d : ℕ} (σ : SlotLabel G d) (a : V)

/-- `g̃_R = E b_{P,R}`. -/
noncomputable def gtil (K₀ : ℝ) (D₀ k : ℕ) (q : V × Fin (d + 1)) : ℝ :=
  ∑ l ∈ liveSet G a, disp G d l * bP σ a K₀ D₀ k l q

lemma bP_nonneg (K₀ : ℝ) (D₀ k : ℕ) (l : List V) (q : V × Fin (d + 1)) :
    0 ≤ bP σ a K₀ D₀ k l q := by unfold bP; split_ifs <;> norm_num

lemma bP_le_allowed (K₀ : ℝ) (D₀ k : ℕ) (l : List V) (q : V × Fin (d + 1)) :
    bP σ a K₀ D₀ k l q ≤ (by classical exact if allowedIn σ l q then 1 else 0) := by
  classical
  unfold bP
  split_ifs with h1 h2 h2
  · norm_num
  · exact absurd h1.2 h2
  · norm_num
  · norm_num

lemma bP_class {K₀ : ℝ} {D₀ k : ℕ} {l : List V} {q : V × Fin (d + 1)}
    (h : bP σ a K₀ D₀ k l q ≠ 0) : scaleIdx (visit G d a q.1) = k ∧ q.1 ∈ l := by
  classical
  unfold bP at h
  split_ifs at h with h1
  · have := h1.1
    unfold Fset goodIn at this
    rw [Finset.mem_filter, Finset.mem_filter, List.mem_toFinset] at this
    exact ⟨this.1.2.1, this.1.1⟩
  · exact absurd rfl h

variable (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
include hd hdeg

lemma gtil_nonneg (K₀ : ℝ) (D₀ k : ℕ) (q : V × Fin (d + 1)) : 0 ≤ gtil σ a K₀ D₀ k q :=
  Finset.sum_nonneg fun l hl => mul_nonneg (disp_nonneg a hd hdeg hl) (bP_nonneg σ a K₀ D₀ k l q)

lemma gtil_le_gvec (K₀ : ℝ) (D₀ k : ℕ) (q : V × Fin (d + 1)) :
    gtil σ a K₀ D₀ k q ≤ gvec σ a q := by
  classical
  rw [gvec_eq_disp]
  refine Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_left ?_ (disp_nonneg a hd hdeg hl)
  convert bP_le_allowed σ a K₀ D₀ k l q

lemma gtil_eq_zero_of_class {K₀ : ℝ} {D₀ k : ℕ} {q : V × Fin (d + 1)}
    (h : scaleIdx (visit G d a q.1) ≠ k) : gtil σ a K₀ D₀ k q = 0 :=
  Finset.sum_eq_zero fun l _ => by
    by_cases hb : bP σ a K₀ D₀ k l q = 0
    · rw [hb, mul_zero]
    · exact absurd (bP_class σ a hb).1 h

lemma gtil_le_exp (K₀ : ℝ) (D₀ k : ℕ) (q : V × Fin (d + 1)) :
    gtil σ a K₀ D₀ k q ≤ Real.exp (1 - 2 ^ k) := by
  by_cases hc : scaleIdx (visit G d a q.1) = k
  · have h1 := gtil_le_gvec σ a hd hdeg K₀ D₀ k q
    have h2 := gvec_le_visit σ a q
    by_cases h0 : visit G d a q.1 = 0
    · have := gtil_nonneg σ a hd hdeg K₀ D₀ k q
      linarith [Real.exp_pos (1 - 2 ^ k)]
    · have hpos : 0 < visit G d a q.1 := lt_of_le_of_ne (visit_nonneg G d a _) (Ne.symm h0)
      have := (scaleIdx_bounds hpos (visit_le_one hd hdeg a q.1)).2
      rw [hc] at this; linarith
  · rw [gtil_eq_zero_of_class σ a hd hdeg hc]; exact (Real.exp_pos _).le

/-- `Σ_R g̃_R ≤ g` (the classes are disjoint). -/
lemma sum_gtil_le (K₀ : ℝ) (D₀ : ℕ) (S : Finset ℕ) (q : V × Fin (d + 1)) :
    ∑ k ∈ S, gtil σ a K₀ D₀ k q ≤ gvec σ a q := by
  by_cases hc : scaleIdx (visit G d a q.1) ∈ S
  · rw [Finset.sum_eq_single_of_mem _ hc
      (fun k _ hk => gtil_eq_zero_of_class σ a hd hdeg (Ne.symm hk))]
    exact gtil_le_gvec σ a hd hdeg K₀ D₀ _ q
  · rw [Finset.sum_eq_zero (fun k hk => gtil_eq_zero_of_class σ a hd hdeg
      (fun h => hc (h ▸ hk)))]
    exact gvec_nonneg σ a q

end Walks
end CritFPTAS
