import CritFPTAS.WalksLostB

/-!
# The lost-mass estimate (green.tex proof of eq. `lostflow`)

`Σ_v h(v) N(v) ≤ Σ_{v bad} h(v)² + (2/K) Σ_v [v good] h(v)² Σ_w W_{R(v)}(v,w) G(v,w)` with
`K = K₀ √B`: Markov on the retention sum, the two-point bound, and symmetry of `W` and `G`.
-/

namespace CritFPTAS
namespace Walks

open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {d : ℕ} (σ : SlotLabel G d) (a : V)

/-- Good vertices of class `k`. -/
noncomputable def goodSet (G : SimpleGraph V) [DecidableRel G.Adj] (d D₀ k : ℕ) (a : V) :
    Finset V := by
  classical exact Finset.univ.filter (fun w => scaleIdx (visit G d a w) = k ∧ isGood G d D₀ k w)

open Classical in
/-- The symmetric kernel `F(v,w) = [v,w good of the same class] W_{R(v)}(v,w) G(v,w)`. -/
noncomputable def Fker (D₀ : ℕ) (v w : V) : ℝ :=
  if w ∈ goodSet G d D₀ (scaleIdx (visit G d a v)) a ∧
      v ∈ goodSet G d D₀ (scaleIdx (visit G d a v)) a then
    Wmat σ D₀ (scaleIdx (visit G d a v)) v w * greenFn G d v w else 0

lemma Fker_symm (D₀ : ℕ) (v w : V) : Fker σ a D₀ v w = Fker σ a D₀ w v := by
  classical
  unfold Fker goodSet
  by_cases h : (w ∈ Finset.univ.filter (fun w => scaleIdx (visit G d a w) =
      scaleIdx (visit G d a v) ∧ isGood G d D₀ (scaleIdx (visit G d a v)) w) ∧
      v ∈ Finset.univ.filter (fun w => scaleIdx (visit G d a w) =
        scaleIdx (visit G d a v) ∧ isGood G d D₀ (scaleIdx (visit G d a v)) w))
  · have hc : scaleIdx (visit G d a w) = scaleIdx (visit G d a v) := (Finset.mem_filter.1 h.1).2.1
    rw [if_pos h, if_pos (by rw [hc]; exact ⟨h.2, h.1⟩), hc, Wmat_symm, greenFn_symm]
  · rw [if_neg h, if_neg]
    intro h'
    apply h
    have hc : scaleIdx (visit G d a v) = scaleIdx (visit G d a w) := (Finset.mem_filter.1 h'.1).2.1
    rw [hc]; exact ⟨h'.2, h'.1⟩

variable (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
include hd hdeg

lemma Fker_nonneg (D₀ : ℕ) (v w : V) : 0 ≤ Fker σ a D₀ v w := by
  classical
  unfold Fker; split_ifs
  · exact mul_nonneg (Wmat_nonneg σ hd D₀ _ v w) (greenFn_nonneg G d v w)
  · exact le_rfl

lemma pair_le_green (v w : V) :
    ∑ l ∈ liveSet G a, disp G d l * (if v ∈ l ∧ w ∈ l then (1 : ℝ) else 0) ≤
      visit G d a v * greenFn G d v w + visit G d a w * greenFn G d w v := by
  by_cases hvw : v = w
  · subst hvw
    have h1 : ∑ l ∈ liveSet G a, disp G d l * (if v ∈ l ∧ v ∈ l then (1 : ℝ) else 0) =
        visit G d a v := by
      rw [visit_eq_disp]; exact Finset.sum_congr rfl fun l _ => by simp only [and_self]
    rw [h1, greenFn_self]; linarith [visit_nonneg G d a v]
  · exact two_point hd hdeg a v w hvw

open Classical in
/-- Per-vertex lost mass. For `K > 0`:
`h(v) N(v) ≤ [v bad] h(v)² + K⁻¹ Σ_w F(v,w) (h(v)² + h(v) h(w))`. -/
lemma mass_pointwise (K₀ : ℝ) (D₀ : ℕ) (hK : 0 < K₀ * Real.sqrt (∑ x, visit G d a x ^ 2))
    (v : V) :
    visit G d a v * lostMass σ a K₀ D₀ v ≤
      (if isGood G d D₀ (scaleIdx (visit G d a v)) v then 0 else visit G d a v ^ 2) +
      (K₀ * Real.sqrt (∑ x, visit G d a x ^ 2))⁻¹ *
        ∑ w, Fker σ a D₀ v w * (visit G d a v ^ 2 + visit G d a v * visit G d a w) := by
  classical
  set K := K₀ * Real.sqrt (∑ x, visit G d a x ^ 2)
  set c := scaleIdx (visit G d a v)
  have hv0 := visit_nonneg G d a v
  have hN_le : lostMass σ a K₀ D₀ v ≤ visit G d a v := by
    rw [visit_eq_disp, lostMass]
    refine Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_left ?_ (disp_nonneg a hd hdeg hl)
    split_ifs with h1 h2 h2
    · norm_num
    · exact absurd h1.1 h2
    · norm_num
    · norm_num
  have hrest : 0 ≤ K⁻¹ * ∑ w, Fker σ a D₀ v w * (visit G d a v ^ 2 + visit G d a v * visit G d a w) :=
    mul_nonneg (inv_nonneg.2 hK.le) (Finset.sum_nonneg fun w _ => mul_nonneg
      (Fker_nonneg σ a hd hdeg D₀ v w) (by have := visit_nonneg G d a w; positivity))
  by_cases hg : isGood G d D₀ c v
  · rw [if_pos hg, zero_add]
    have hvT : v ∈ goodSet G d D₀ c a := by
      unfold goodSet; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, hg⟩
    -- Markov on the retention sum
    have hN : lostMass σ a K₀ D₀ v ≤ K⁻¹ * ∑ w ∈ goodSet G d D₀ c a,
        Wmat σ D₀ c v w * ∑ l ∈ liveSet G a, disp G d l * (if v ∈ l ∧ w ∈ l then 1 else 0) := by
      rw [lostMass, Finset.mul_sum]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun l hl => ?_
      have hD := disp_nonneg a hd hdeg hl
      have hsumW : ∑ w ∈ goodIn (G := G) (d := d) a D₀ c l, Wmat σ D₀ c v w =
          ∑ w ∈ goodSet G d D₀ c a, Wmat σ D₀ c v w * (if w ∈ l then 1 else 0) := by
        unfold goodIn goodSet
        rw [Finset.sum_filter, Finset.sum_filter]
        rw [← Finset.sum_subset (Finset.subset_univ l.toFinset)]
        · refine Finset.sum_congr rfl fun w hw => ?_
          have : w ∈ l := List.mem_toFinset.1 hw
          simp [this]
        · intro w _ hw
          have : w ∉ l := fun h => hw (List.mem_toFinset.2 h)
          simp [this]
      by_cases hvl : v ∈ l
      · by_cases hF : v ∈ Fset σ a K₀ D₀ c l
        · rw [if_neg (fun h => h.2 hF), mul_zero]
          exact Finset.sum_nonneg fun w hw => by
            have := Wmat_nonneg σ hd D₀ c v w
            have : 0 ≤ K⁻¹ := inv_nonneg.2 hK.le
            split_ifs <;> positivity
        · rw [if_pos ⟨hvl, hF⟩, mul_one]
          have hvgi : v ∈ goodIn (G := G) (d := d) a D₀ c l := by
            unfold goodIn; exact Finset.mem_filter.2 ⟨List.mem_toFinset.2 hvl, rfl, hg⟩
          have hgt : K < ∑ w ∈ goodIn (G := G) (d := d) a D₀ c l, Wmat σ D₀ c v w := by
            unfold Fset at hF; rw [Finset.mem_filter] at hF; push Not at hF; exact hF hvgi
          rw [hsumW] at hgt
          have : ∑ w ∈ goodSet G d D₀ c a, K⁻¹ * (Wmat σ D₀ c v w *
              (disp G d l * (if v ∈ l ∧ w ∈ l then 1 else 0))) =
              disp G d l * (K⁻¹ * ∑ w ∈ goodSet G d D₀ c a, Wmat σ D₀ c v w *
                (if w ∈ l then 1 else 0)) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun w _ => ?_
            simp only [hvl, true_and]; ring
          rw [this]
          apply le_mul_of_one_le_right hD
          rw [← div_eq_inv_mul, one_le_div hK]; exact hgt.le
      · rw [if_neg (fun h => hvl h.1), mul_zero]
        exact Finset.sum_nonneg fun w _ => by simp [hvl]
    have hN2 : visit G d a v * lostMass σ a K₀ D₀ v ≤ visit G d a v * (K⁻¹ *
        ∑ w ∈ goodSet G d D₀ c a, Wmat σ D₀ c v w *
          (visit G d a v * greenFn G d v w + visit G d a w * greenFn G d w v)) := by
      refine mul_le_mul_of_nonneg_left (hN.trans ?_) hv0
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 hK.le)
      exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
        (pair_le_green a hd hdeg v w) (Wmat_nonneg σ hd D₀ c v w)
    refine hN2.trans (le_of_eq ?_)
    have hF : ∀ w, Fker σ a D₀ v w * (visit G d a v ^ 2 + visit G d a v * visit G d a w) =
        if w ∈ goodSet G d D₀ c a then Wmat σ D₀ c v w * greenFn G d v w *
          (visit G d a v ^ 2 + visit G d a v * visit G d a w) else 0 := by
      intro w; unfold Fker
      by_cases hw : w ∈ goodSet G d D₀ c a
      · rw [if_pos ⟨hw, hvT⟩, if_pos hw]
      · rw [if_neg (fun h => hw h.1), if_neg hw, zero_mul]
    rw [Finset.sum_congr rfl (fun w _ => hF w), Finset.sum_ite_mem, Finset.univ_inter,
      mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [greenFn_symm G d w v]; ring
  · rw [if_neg hg]
    have : visit G d a v * lostMass σ a K₀ D₀ v ≤ visit G d a v ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_left hN_le hv0
    linarith

end Walks
end CritFPTAS
