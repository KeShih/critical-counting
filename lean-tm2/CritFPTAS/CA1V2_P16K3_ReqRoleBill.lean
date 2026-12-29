import CritFPTAS.CA1V2_P16K3_ReqRoleBranch
import CritFPTAS.CA1V2_P16K3_ArrowModes

/-! Add orbit estimates in the square norm. Mode covers can overlap.
All menus are finite and only the one-coordinate sums are used. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRole
open Finset ArrowForest
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {d t : ℕ}
section Cell
variable {α ι J β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β] [Fintype J]

omit [DecidableEq β] in
theorem cover_sq (S : J → Finset α) (W : α → ℝ) (hw : ∀ u, 0 ≤ W u)
    (M : ι → Finset β) (c : ι → β → ℝ) (P : α → (ι → β) → Prop)
    {Z y : ℝ} (hZ : 0 ≤ Z)
    (hcov : ∀ j, ∀ u ∈ S j, W u ≠ 0 → ∃ b ∈ Fintype.piFinset M, P u b)
    (hc : ∀ i, ∀ b ∈ M i, 0 ≤ c i b) (hy : ∀ i, ∑ b ∈ M i, c i b ≤ y)
    (hcell : ∀ b ∈ Fintype.piFinset M,
      ∑ j, (∑ u ∈ (S j).filter (fun u => P u b), W u)^2 ≤ (∏ i, c i (b i))^2 * Z) :
    ∑ j, (∑ u ∈ S j, W u)^2 ≤ (y ^ Fintype.card ι)^2 * Z := by
  let T := Fintype.piFinset M
  let C (b : ι → β) := ∏ i, c i (b i)
  let Y (b : ι → β) (j : J) := ∑ u ∈ (S j).filter (fun u => P u b), W u
  have hc' (b) (hb : b ∈ T) : 0 ≤ C b :=
    prod_nonneg fun i _ => hc i _ (Fintype.mem_piFinset.mp hb i)
  have hsum : ∑ b ∈ T, C b ≤ y ^ Fintype.card ι := by
    unfold C T
    rw [← prod_univ_sum M c]
    have h := prod_le_prod₀ (s := univ) (fun i _ => sum_nonneg (hc i)) (fun i _ => hy i)
    simpa only [prod_const,card_univ] using h
  refine le_trans ?_ ((Arrow.combine_sq T Y C hZ hc' hcell).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sum_nonneg hc') hsum 2) hZ))
  refine sum_le_sum fun j _ => pow_le_pow_left₀ (sum_nonneg fun u _ => hw u) ?_ 2
  simp only [Y,sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun u hu => ?_
  have hn (b) (_ : b ∈ T) : 0 ≤ if P u b then W u else 0 :=
    ite_nonneg (hw u) le_rfl
  by_cases hz : W u = 0
  · exact hz.le.trans (sum_nonneg hn)
  obtain ⟨b,hb,hp⟩ := hcov j u hu hz
  exact (le_of_eq (if_pos hp : (if P u b then W u else 0) = W u).symm).trans
    (single_le_sum hn hb)

end Cell

variable (G : Finset (Finset (Atom d t))) (w a : Atom d t → ℝ)
  {J : Type*} [Fintype J] (mark : J → Atom d t → Prop) (needPair : Prop)

def cells (k : ℕ) (r : Fin (k+1)) (j : J) :=
  menu (verts G) (mark j) (spine (ordinary G) needPair) k r

def value {k : ℕ} (u : Fin (k+1) → Atom d t) :=
  ∏ i, w (u i) * Real.exp (a (u i))

theorem tally_sq {y Z : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1/2) (hZ : 0 ≤ Z)
    (hkr : ∀ k ∈ range (verts G).card, ∀ r : Fin (k+1),
      ∑ j, (∑ u ∈ cells G mark needPair k r j, value w a u)^2 ≤ (y^(k+1))^2 * Z) :
    ∑ j, tally G w a (mark j) needPair ^ 2 ≤ (4*y)^2 * Z := by
  let Y := fun (k : ℕ) (r : Fin (k+1)) (j : J) =>
    ∑ u ∈ cells G mark needPair k r j, value w a u
  have hk (k : ℕ) (hk : k ∈ range (verts G).card) :
      ∑ j, (∑ r, Y k r j)^2 ≤ (((k : ℝ)+1) * y^(k+1))^2 * Z := by
    have hh := Arrow.combine_sq univ (Y k) (fun _ => y^(k+1)) hZ (fun _ _ => pow_nonneg hy _)
      (fun r _ => hkr k hk r)
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] using hh
  have hC : ∑ k ∈ range (verts G).card, ((k : ℝ)+1) * y^(k+1) ≤ 4*y := by
    simp_rw [pow_succ,← mul_assoc]
    rw [← sum_mul]
    apply mul_le_mul_of_nonneg_right _ hy
    refine (altNamed.sum_succ_pow_le hy (by linarith) (verts G).card).trans ?_
    rw [div_le_iff₀ (pow_pos (by linarith : 0 < 1-y) 2)]
    nlinarith [sq_nonneg (1/2-y)]
  refine (Arrow.combine_sq (range (verts G).card) (fun k j => ∑ r, Y k r j)
    (fun k => ((k : ℝ)+1) * y^(k+1)) hZ (fun _ _ => by positivity) hk).trans ?_
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) hC 2) hZ

theorem tally_modes {β : Type*} [DecidableEq β] {y Z : ℝ}
    (hy : 0 ≤ y) (hy' : y ≤ 1/2) (hZ : 0 ≤ Z) (hw : ∀ u, 0 ≤ w u)
    (hs : ∀ k ∈ range (verts G).card, ∀ r : Fin (k+1),
      ∃ (M : Fin (k+1) → Finset β) (c : Fin (k+1) → β → ℝ)
        (P : (Fin (k+1) → Atom d t) → (Fin (k+1) → β) → Prop),
        (∀ j, ∀ u ∈ cells G mark needPair k r j, value w a u ≠ 0 →
          ∃ b ∈ Fintype.piFinset M, P u b) ∧
        (∀ i, ∀ b ∈ M i, 0 ≤ c i b) ∧ (∀ i, ∑ b ∈ M i, c i b ≤ y) ∧
        (∀ b ∈ Fintype.piFinset M,
          ∑ j, (∑ u ∈ (cells G mark needPair k r j).filter (fun u => P u b),
            value w a u)^2 ≤ (∏ i, c i (b i))^2 * Z)) :
    ∑ j, tally G w a (mark j) needPair ^ 2 ≤ (4*y)^2 * Z := by
  refine tally_sq G w a mark needPair hy hy' hZ ?_
  intro k hk r
  obtain ⟨M,c,P,hcov,hc,hc',hcell⟩ := hs k hk r
  simpa only [Fintype.card_fin] using
    cover_sq (cells G mark needPair k r) (value w a)
      (fun u => prod_nonneg fun i _ => mul_nonneg (hw _) (Real.exp_pos _).le)
      M c P hZ hcov hc hc' hcell

end CritFPTAS.CA1V2J.P16.P16K3.ReqRole
end
