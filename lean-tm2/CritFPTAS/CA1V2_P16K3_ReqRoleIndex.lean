import CritFPTAS.CA1V2_P16K3_ReqRoleBill

/-! The anchor used to cover a path may depend on the requested time. -/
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
theorem cover_at_sq (S : J → Finset α) (W : α → ℝ) (hw : ∀ u, 0 ≤ W u)
    (M : ι → Finset β) (c : ι → β → ℝ) (P : J → α → (ι → β) → Prop)
    {Z y : ℝ} (hZ : 0 ≤ Z)
    (hcov : ∀ j, ∀ u ∈ S j, W u ≠ 0 → ∃ b ∈ Fintype.piFinset M, P j u b)
    (hc : ∀ i, ∀ b ∈ M i, 0 ≤ c i b) (hy : ∀ i, ∑ b ∈ M i, c i b ≤ y)
    (hcell : ∀ b ∈ Fintype.piFinset M,
      ∑ j, (∑ u ∈ (S j).filter (fun u => P j u b), W u)^2 ≤ (∏ i, c i (b i))^2 * Z) :
    ∑ j, (∑ u ∈ S j, W u)^2 ≤ (y ^ Fintype.card ι)^2 * Z := by
  let T := Fintype.piFinset M
  let C (b : ι → β) := ∏ i, c i (b i)
  let Y (b : ι → β) (j : J) := ∑ u ∈ (S j).filter (fun u => P j u b), W u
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
  have hn (b) (_ : b ∈ T) : 0 ≤ if P j u b then W u else 0 :=
    ite_nonneg (hw u) le_rfl
  by_cases hz : W u = 0
  · exact hz.le.trans (sum_nonneg hn)
  obtain ⟨b,hb,hp⟩ := hcov j u hu hz
  exact (le_of_eq (if_pos hp : (if P j u b then W u else 0) = W u).symm).trans
    (single_le_sum hn hb)

omit [DecidableEq β] in
theorem menu_cover (S : J → Finset α) (V : β → Prop)
    (P : J → α → (ι → β) → Prop)
    (h : ∀ j, ∀ u ∈ S j, ∃ b, (∀ i, V (b i)) ∧ P j u b) :
    ∃ M : ι → Finset β, (∀ i, ∀ b ∈ M i, V b) ∧
      ∀ j, ∀ u ∈ S j, ∃ b ∈ Fintype.piFinset M, P j u b := by
  let D := univ.sigma S
  have ht (z : ↥D) : ∃ b, (∀ i, V (b i)) ∧ P z.val.1 z.val.2 b :=
    h _ _ (mem_sigma.mp z.property).2
  let B (z : ↥D) := (ht z).choose
  let M := fun i => D.attach.image fun z => B z i
  refine ⟨M,?_,?_⟩
  · intro i b hb
    obtain ⟨z,_,rfl⟩ := mem_image.mp hb
    exact (ht z).choose_spec.1 i
  · intro j u hu
    let z : ↥D := ⟨⟨j,u⟩,mem_sigma.mpr ⟨mem_univ _,hu⟩⟩
    exact ⟨B z,Fintype.mem_piFinset.mpr (fun i => mem_image_of_mem (fun z => B z i)
      (mem_attach _ z)),(ht z).choose_spec.2⟩

end Cell

variable (G : Finset (Finset (Atom d t))) (w a : Atom d t → ℝ)
  {J : Type*} [Fintype J] (mark : J → Atom d t → Prop) (needPair : Prop)

theorem tally_at_modes {β : Type*} [DecidableEq β] {y Z : ℝ}
    (hy : 0 ≤ y) (hy' : y ≤ 1/2) (hZ : 0 ≤ Z) (hw : ∀ u, 0 ≤ w u)
    (hs : ∀ k ∈ range (verts G).card, ∀ r : Fin (k+1),
      ∃ (M : Fin (k+1) → Finset β) (c : Fin (k+1) → β → ℝ)
        (P : J → (Fin (k+1) → Atom d t) → (Fin (k+1) → β) → Prop),
        (∀ j, ∀ u ∈ cells G mark needPair k r j, value w a u ≠ 0 →
          ∃ b ∈ Fintype.piFinset M, P j u b) ∧
        (∀ i, ∀ b ∈ M i, 0 ≤ c i b) ∧ (∀ i, ∑ b ∈ M i, c i b ≤ y) ∧
        (∀ b ∈ Fintype.piFinset M,
          ∑ j, (∑ u ∈ (cells G mark needPair k r j).filter (fun u => P j u b),
            value w a u)^2 ≤ (∏ i, c i (b i))^2 * Z)) :
    ∑ j, tally G w a (mark j) needPair ^ 2 ≤ (4*y)^2 * Z := by
  refine tally_sq G w a mark needPair hy hy' hZ ?_
  intro k hk r
  obtain ⟨M,c,P,hcov,hc,hc',hcell⟩ := hs k hk r
  simpa only [Fintype.card_fin] using
    cover_at_sq (cells G mark needPair k r) (value w a)
      (fun u => prod_nonneg fun i _ => mul_nonneg (hw _) (Real.exp_pos _).le)
      M c P hZ hcov hc hc' hcell

theorem tally_valid {β : Type*} [DecidableEq β] {y Z : ℝ}
    (hy : 0 ≤ y) (hy' : y ≤ 1/2) (hZ : 0 ≤ Z) (hw : ∀ u, 0 ≤ w u)
    (V : β → Prop) (c : β → ℝ)
    (hc : ∀ b, V b → 0 ≤ c b)
    (hm : ∀ B : Finset β, (∀ b ∈ B, V b) → ∑ b ∈ B, c b ≤ y)
    (P : ∀ k, Fin (k+1) → J → (Fin (k+1) → Atom d t) → (Fin (k+1) → β) → Prop)
    (hcov : ∀ k, ∀ r : Fin (k+1), ∀ j, ∀ u ∈ cells G mark needPair k r j,
      ∃ b, (∀ i, V (b i)) ∧ P k r j u b)
    (hcell : ∀ k, ∀ r : Fin (k+1), ∀ b, (∀ i, V (b i)) →
      ∑ j, (∑ u ∈ (cells G mark needPair k r j).filter (fun u => P k r j u b),
        value w a u)^2 ≤ (∏ i, c (b i))^2 * Z) :
    ∑ j, tally G w a (mark j) needPair ^ 2 ≤ (4*y)^2 * Z := by
  refine tally_at_modes (β := β) G w a mark needPair hy hy' hZ hw ?_
  intro k _ r
  obtain ⟨M,hM,h⟩ := menu_cover _ V _ (hcov k r)
  exact ⟨M,fun _ => c,P k r,fun j u hu _ => h j u hu,
    fun i b hb => hc b (hM i b hb),fun i => hm _ (hM i),
    fun b hb => hcell k r b (fun i => hM i _ (Fintype.mem_piFinset.mp hb i))⟩

end CritFPTAS.CA1V2J.P16.P16K3.ReqRole
end
