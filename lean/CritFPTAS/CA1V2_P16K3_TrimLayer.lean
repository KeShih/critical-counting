import CritFPTAS.CA1V2_P16K3_TrimBasis

/-! The first moment at double tilt pays the walls at all sites. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K2Skeptic.DartCX.Cluster
open Finset
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι] [Fintype ι]
  (w : α → ℝ) (f : α → Finset ι) (R : α → α → Prop) (G : Finset (Finset α)) (q : ℝ)

  (wall : Finset α → Prop)


def layer (P : Finset α → Prop) (i : ι) : ℝ :=
  ∑ B ∈ G with P B ∧ i ∈ B.biUnion f, raised w f q B

omit [Fintype ι] in
theorem layer_nn (hw : ∀ a, 0 ≤ w a) (hq : 1 ≤ q) (P : Finset α → Prop) (i : ι) :
    0 ≤ layer w f G q P i := sum_nonneg fun S _ => raised_nn w f q hw hq S

omit [Fintype ι] in
theorem split_load (i : ι) :
    load w f R G q i = layer w f (blocks R G) q (fun B => ¬wall B) i +
      layer w f (blocks R G) q wall i := by
  simp only [load,layer,sum_filter,← sum_add_distrib]
  exact sum_congr rfl fun S _ => by by_cases h : wall S <;> simp [h]

omit [DecidableEq α] in
theorem layer_sum (P : Finset α → Prop) :
    ∑ i, layer w f G q P i =
      ∑ B ∈ G with P B, ((B.biUnion f).card : ℝ) * raised w f q B := by
  simp only [layer,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun B _ => ?_
  by_cases h : P B
  · have he : univ.filter (fun i => i ∈ B.biUnion f) = B.biUnion f := by ext; simp
    simp only [h,true_and,if_true,← sum_filter,he,sum_const,nsmul_eq_mul]
  · simp [h]

theorem layer_le (hw : ∀ a, 0 ≤ w a) {σ : ℝ} (hs : 0 < σ) (P : Finset α → Prop) :
    ∑ i, layer w f G (Real.exp σ) P i ≤
      (∑ B ∈ G with P B, raised w f (Real.exp (2*σ)) B) / σ := by
  rw [layer_sum,le_div_iff₀ hs,sum_mul]
  refine sum_le_sum fun B _ => ?_
  let n := (B.biUnion f).card
  have hn : (n:ℝ) * σ ≤ Real.exp σ ^ n := by
    rw [← Real.exp_nat_mul]
    linarith only [Real.add_one_le_exp ((n:ℝ)*σ)]
  have he : Real.exp (2*σ) ^ n = Real.exp σ ^ n * Real.exp σ ^ n := by
    rw [two_mul,Real.exp_add,mul_pow]
  change (n:ℝ) * (wt w B * Real.exp σ ^ n) * σ ≤ wt w B * Real.exp (2 * σ) ^ n
  rw [he]
  have hb := wt_nonneg w hw B
  calc
    _ = (wt w B * Real.exp σ ^ n) * ((n:ℝ) * σ) := by ring
    _ ≤ (wt w B * Real.exp σ ^ n) * Real.exp σ ^ n :=
      mul_le_mul_of_nonneg_left hn (by positivity)
    _ = _ := by ring

omit [Fintype ι] in
theorem raised_le (hw : ∀ a, 0 ≤ w a) {σ : ℝ} (hs : 0 < σ) (B : Finset α) :
    raised w f (Real.exp σ) B ≤ raised w f (Real.exp (2*σ)) B :=
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le
    (Real.exp_le_exp.mpr (by linarith only [hs])) _) (wt_nonneg w hw B)

theorem layer_account (hw : ∀ a, 0 ≤ w a) {σ : ℝ} (hs : 0 < σ)
    (X Y : ℝ)
    (hx : (∑ i, layer w f G (Real.exp σ) (fun B => ¬ wall B) i ^ 2) ≤ X)
    (hy : (∑ B ∈ G with wall B, raised w f (Real.exp (2*σ)) B) ≤ Y) :
    let t := Real.exp σ - 1
    (4 + 2*t^2) * (∑ i, fee t (layer w f G (Real.exp σ) (fun B => ¬ wall B) i)
      (layer w f G (Real.exp σ) wall i)) + (∑ B ∈ G with wall B, raised w f (Real.exp σ) B) ≤
      (4 + 2*t^2) * (X / t^2 + Y / σ / t) + Y := by
  intro t
  have ht : 0 < t := sub_pos.mpr (Real.one_lt_exp_iff.mpr hs)
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) ?_
  · simp only [fee,div_pow,sum_add_distrib,← sum_div]
    exact add_le_add (div_le_div_of_nonneg_right hx (sq_nonneg _))
      (div_le_div_of_nonneg_right ((layer_le w f G hw hs wall).trans
        (div_le_div_of_nonneg_right hy hs.le)) ht.le)
  · exact le_trans (sum_le_sum fun B _ => raised_le w f hw hs B) hy

omit [Fintype ι] in
theorem inject_raised {κ : Type*} [DecidableEq κ] (hw : ∀ a, 0 ≤ w a) (hq : 1 ≤ q)
    (A : Finset κ) (E : κ → Finset α) (hi : Set.InjOn E (A : Set κ))
    (T : Finset κ) (ht : T ⊆ A) (hl : ∀ x ∈ T, Linked R (E x))
    (P : Finset α → Prop) [DecidablePred P] (hp : ∀ x ∈ T, P (E x)) :
    (∑ x ∈ T, wt w (E x)) ≤
      ∑ B ∈ blocks R (A.image E) with P B, raised w f q B := by
  have hi' : Set.InjOn E (T : Set κ) := fun _ hx _ hy => hi (ht hx) (ht hy)
  have hs : T.image E ⊆ (blocks R (A.image E)).filter P := by
    intro B hB
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hB
    exact mem_filter.mpr ⟨member_block _ _ _ (mem_image_of_mem _ (ht hx)) (hl x hx),hp x hx⟩
  rw [← sum_image (f := wt w) hi']
  refine le_trans (sum_le_sum fun B _ => wt_le_raised w f q hw hq B) ?_
  exact sum_le_sum_of_subset_of_nonneg hs fun B _ _ => raised_nn w f q hw hq B

end CritFPTAS.CA1V2J.P16.P16K2Skeptic.DartCX.Cluster
end
