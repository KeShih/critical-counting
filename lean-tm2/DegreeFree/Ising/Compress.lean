import CriticalCounting.Walks.Ising.TableError

/-!
The greedy averaging estimate specialized to an arbitrary subprobability
on frozen sets. The proof follows Walks.Ising.TableError. The Gram oracle
is supplied separately because it depends on the scan process.
-/

namespace CriticalCounting.Threshold.Spin
open Finset CriticalCounting.Walks CriticalCounting.Walks.Ising
open CriticalCounting.Walks.Ising.Lists CriticalCounting.Walks.Ising.Table
open scoped RealInnerProductSpace

abbrev Gram (D : Type) := SList D → SList D → ℚ

variable {D V : Type}

def shrink (G : Gram D) (M : ℕ) (m : Mix D) : Mix D :=
  (herd M (fun i : Fin m.length => m[i].1) (fun i j => G m[i].2 m[j].2)).map
    fun i => ((M : ℚ)⁻¹, m[i].2)

theorem shrink_size (G : Gram D) (M : ℕ) (m : Mix D) : (shrink G M m).length ≤ M := by
  simp only [shrink,List.length_map]
  exact herd_length_le _ _ _

theorem shrink_prob [Fintype D] [DecidableEq D] (G : Gram D) {M : ℕ} (hM : 1 ≤ M) {m : Mix D} (hm : IsProb m) :
    IsProb (shrink G M m) := by
  refine ⟨fun p hp => ?_, ?_⟩
  · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hp
    positivity
  · simp only [shrink]
    rw [mass_map_const, herd_length _ _ _ (length_pos_of_isProb hm)]
    have : (M : ℚ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
    field_simp

variable [DecidableEq V] [Fintype V] [Fintype D] [DecidableEq D]

def Represents (N : TurnNet V D ℚ) (μ : Finset V → ℝ) (G : Gram D) : Prop :=
  ∀ L R, (G L R : ℝ) = ∑ S, μ S * ∑ e, ans N L S e * ans N R S e

variable (N : TurnNet V D ℚ) {μ : Finset V → ℝ} {G : Gram D} {M : ℕ}

theorem shrink_sq (hμ : ∀ S, 0 ≤ μ S) (hμ1 : ∑ S, μ S ≤ 1)
    (hG : Represents N μ G) (hM : 1 ≤ M) {m : Mix D} (hm : IsProb m) :
    ∑ S, μ S * ∑ e, (mans N (shrink G M m) S e - mans N m S e) ^ 2 ≤ 1 / M := by
  set w : Fin m.length → ℚ := fun i => m[i].1 with hw
  set K : Fin m.length → Fin m.length → ℚ := fun i j => G m[i].2 m[j].2
    with hK
  set v : Fin m.length → EuclideanSpace ℝ (Finset V × D) := fun i => scale μ (ansv N m[i].2)
    with hv
  have hv1 : ∀ i, ‖v i‖ ≤ 1 := fun i => norm_scale_ansv_le N hμ hμ1 _
  have hw0 : ∀ i, 0 ≤ w i := fun i => hm.1 _ (List.getElem_mem _)
  have hw1 : ∑ i, w i = 1 := by
    have := Fin.sum_univ_fun_getElem m Prod.fst
    simp only [hw]
    rw [← hm.2, mass]
    simp [this]
  have hKv : ∀ i j, (K i j : ℝ) = ⟪v i, v j⟫ := by
    intro i j
    rw [hv, inner_scale hμ, hK]
    dsimp only
    exact hG _ _
  have H := norm_herd_sub_le M hM w K v hv1 hw0 hw1 hKv
  -- identify the vector of Lemma 1.1
  have hX : (M : ℝ)⁻¹ • ((herd M w K).map v).sum - ∑ i, (w i : ℝ) • v i =
      scale μ (fun p => mans N (shrink G M m) p.1 p.2 - mans N m p.1 p.2) := by
    have e1 : (fun p : Finset V × D => mans N (shrink G M m) p.1 p.2) =
        (M : ℝ)⁻¹ • ((herd M w K).map fun i => ansv N m[i].2).sum := by
      simp only [shrink]
      rw [mans_eq_sum_ansv, List.map_map, List.smul_sum, List.map_map]
      congr 1
      refine List.map_congr_left fun i _ => ?_
      simp
    have e2 : (fun p : Finset V × D => mans N m p.1 p.2) =
        ∑ i, (w i : ℝ) • ansv N m[i].2 := by
      rw [mans_eq_sum_ansv]
      exact (Fin.sum_univ_fun_getElem m fun q => (q.1 : ℝ) • ansv N q.2).symm
    have e3 : (fun p : Finset V × D => mans N (shrink G M m) p.1 p.2 - mans N m p.1 p.2)
        = (fun p : Finset V × D => mans N (shrink G M m) p.1 p.2) -
          (fun p : Finset V × D => mans N m p.1 p.2) := rfl
    rw [e3, e1, e2, map_sub, map_smul, map_list_sum, map_sum, List.map_map]
    simp only [map_smul, hv]
    rfl
  rw [hX] at H
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have H2 := pow_le_pow_left₀ (norm_nonneg _) H 2
  rw [norm_scale_sq hμ, div_pow, one_pow, Real.sq_sqrt hM0.le] at H2
  exact H2

theorem shrink_error (hμ : ∀ S, 0 ≤ μ S) (hμ1 : ∑ S, μ S ≤ 1)
    (hG : Represents N μ G) (hM : 1 ≤ M) {m : Mix D} (hm : IsProb m) :
    ∑ S, μ S * TurnNet.l1 (mans N (shrink G M m) S - mans N m S) ^ 2 ≤
        (Fintype.card D : ℝ) / M := by
  have hcs : ∀ f : D → ℝ, TurnNet.l1 f ^ 2 ≤ (Fintype.card D : ℝ) * ∑ e, f e ^ 2 := by
    intro f
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset D)) (f := fun e => |f e|)
    simpa [TurnNet.l1, sq_abs] using this
  calc ∑ S, μ S *
        TurnNet.l1 (mans N (shrink G M m) S - mans N m S) ^ 2
      ≤ ∑ S, μ S * ((Fintype.card D : ℝ) *
          ∑ e, (mans N (shrink G M m) S e - mans N m S e) ^ 2) :=
        sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hcs _) (hμ S)
    _ = (Fintype.card D : ℝ) * ∑ S, μ S *
          ∑ e, (mans N (shrink G M m) S e - mans N m S e) ^ 2 := by
        rw [mul_sum]
        exact sum_congr rfl fun S _ => by ring
    _ ≤ (Fintype.card D : ℝ) * (1 / M) :=
        mul_le_mul_of_nonneg_left (shrink_sq N hμ hμ1 hG hM hm) (Nat.cast_nonneg _)
    _ = (Fintype.card D : ℝ) / M := by ring

#print axioms shrink_error
end CriticalCounting.Threshold.Spin
