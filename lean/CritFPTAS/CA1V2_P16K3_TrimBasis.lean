import CritFPTAS.CA1V2_P16K3_TrimWall

/-! Time discounts for an arbitrary family of actual role sets.
Multiple arrow components collide at a time site. A connected
component with a wall is paid once at its own first moment. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K2Skeptic.DartCX.Cluster
open Finset
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι] [Fintype ι]
  (w : α → ℝ) (f : α → Finset ι) (R : α → α → Prop) (G : Finset (Finset α)) (q : ℝ)
  (g : α → Finset ι)
  (wall : Finset α → Prop)

def simple (S : Finset α) : Prop := Linked R S ∧ ¬ wall S

lemma member_block (S : Finset α) (hs : S ∈ G) (hl : Linked R S) :
    S ∈ blocks R G :=
  mem_biUnion.mpr ⟨S,hs,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,Closed.refl _,hl⟩⟩

lemma basis_mono {G' : Finset (Finset α)} (hs : G' ⊆ G) :
    blocks R G' ⊆ blocks R G := by
  intro B hB
  obtain ⟨S,hS,hB⟩ := mem_biUnion.mp hB
  exact mem_biUnion.mpr ⟨S,hs hS,hB⟩

omit [Fintype ι] in
lemma raised_nn (hw : ∀ u, 0 ≤ w u) (hq : 1 ≤ q) (B : Finset α) :
    0 ≤ raised w f q B :=
  mul_nonneg (wt_nonneg w hw B) (pow_nonneg (zero_le_one.trans hq) _)

omit [Fintype ι] in
lemma wt_le_raised (hw : ∀ u, 0 ≤ w u) (hq : 1 ≤ q) (B : Finset α) :
    wt w B ≤ raised w f q B :=
  le_mul_of_one_le_right (wt_nonneg w hw B) (one_le_pow₀ hq)

def down (K : ι → ℝ) (B : Finset α) :=
  wt w B * Real.exp (-(∑ i ∈ B.biUnion f, K i))

theorem mixed_separate (N : ℕ)
    (hsym : ∀ u v, R u v → R v u) (hw : ∀ u, 0 ≤ w u) (hq : 1 < q)
    (hG : ∀ S ∈ G, S.Nonempty ∧ Joined f S)
    (hg : ∀ B ∈ blocks R G, B.biUnion f ⊆ B.biUnion g)
    (hsub : ∀ S ∈ G, S.biUnion g ⊆ S.biUnion f)
    (hcnt : ∀ S ∈ G, ∀ i, (S.filter (fun u => i ∈ g u)).card ≤ N)
    (A B : ι → ℝ) (hB : ∀ i, 0 ≤ B i) (hab : ∀ i, load w f R G q i ≤ A i + B i) :
    ∃ H : ι → ℝ, (∀ i, 0 ≤ H i) ∧
      (∑ i, H i) + (∑ S ∈ G with ¬ simple R wall S, down w f H S) ≤
        ((N : ℝ) + 2*(q-1)^2) * (∑ i, fee (q-1) (A i) (B i)) +
          ∑ S ∈ blocks R G with wall S, raised w f q S := by
  let U := G.filter fun S => ¬ Linked R S
  have hu : U ⊆ G := filter_subset _ _
  have hs := basis_mono R G hu
  have hl (i) : load w f R U q i ≤ A i + B i := by
    refine le_trans ?_ (hab i)
    exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hs)
      fun S _ _ => raised_nn w f q hw hq.le S
  obtain ⟨H,hH,hu'⟩ := mixed_discount w f R U q g N hsym hw hq
    (fun S hS => ⟨(hG S (hu hS)).1,(hG S (hu hS)).2,(mem_filter.mp hS).2⟩)
    (fun B h => hg B (hs h)) (fun S hS => hsub S (hu hS))
    (fun S hS => hcnt S (hu hS)) A B hB hl
  refine ⟨H,hH,?_⟩
  let V := G.filter fun S => ¬ simple R wall S
  have he : V.filter (fun S => ¬ Linked R S) = U := by
    ext S
    simp [V,U,simple]
    tauto
  have hd (S) : down w f H S ≤ raised w f q S :=
    le_trans (mul_le_of_le_one_right (wt_nonneg w hw S)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sum_nonneg fun i _ => hH i))))
      (wt_le_raised w f q hw hq.le S)
  have hs' : (V.filter fun S => ¬ ¬ Linked R S) ⊆ (blocks R G).filter wall := by
    intro S hS
    have hl : Linked R S := not_not.mp (mem_filter.mp hS).2
    have hv := mem_filter.mp (show S ∈ V from (mem_filter.mp hS).1)
    exact mem_filter.mpr ⟨member_block R G S hv.1 hl,not_not.mp fun hn => hv.2 ⟨hl,hn⟩⟩
  rw [← sum_filter_add_sum_filter_not V (fun S => ¬ Linked R S),he,← add_assoc]
  refine add_le_add hu' ?_
  exact le_trans (sum_le_sum fun S _ => hd S)
    (sum_le_sum_of_subset_of_nonneg hs' fun S _ _ => raised_nn w f q hw hq.le S)

end CritFPTAS.CA1V2J.P16.P16K2Skeptic.DartCX.Cluster
end
