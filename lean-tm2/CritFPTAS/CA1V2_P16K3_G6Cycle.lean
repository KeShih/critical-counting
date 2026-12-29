import CritFPTAS.CA1V2_P16K3_ArrowSpine
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Summation along a directed cycle of arbitrary size. Project onto the
visited coordinates and pay one marginal bound per newly visited slot.
The family may keep arbitrary simultaneous constraints. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.G6
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
   (S : Finset (ι → α)) (w : ι → α → ℝ) (x : ι → α)

def after (j i : ι) (a : α) : Finset α :=
  (S.filter (fun u => u j = a)).image fun u => u i

def keep (D : Finset ι) (u : ι → α) (i : ι) : α :=
  if i ∈ D then u i else x i

def price (D : Finset ι) :=
  ∑ u ∈ S.image (keep x D), ∏ i ∈ D, w i (u i)

theorem extend (hw : ∀ i a, 0 ≤ w i a)
    {D : Finset ι} {j i : ι} (hj : j ∈ D) (hi : i ∉ D) {C : ℝ}
    (hC : ∀ a, ∑ b ∈ after S j i a, w i b ≤ C) :
    price S w x (insert i D) ≤ price S w x D * C := by
  let T := S.image (keep x (insert i D))
  have hproj : ∀ u ∈ T, keep x D u ∈ S.image (keep x D) := by
    intro u hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    refine mem_image.mpr ⟨v,hv,?_⟩
    funext k
    by_cases hk : k ∈ D <;> simp [keep,hk]
  unfold price
  rw [← sum_fiberwise_of_maps_to (g := keep x D) hproj,sum_mul]
  refine sum_le_sum fun v _ => ?_
  let H := T.filter fun u => keep x D u = v
  have fixed (u) (hu : u ∈ H) (k) (hk : k ∈ D) : u k = v k := by
    simpa [keep,hk] using congrFun (mem_filter.mp hu).2 k
  have hinj : Set.InjOn (fun u : ι → α => u i) (↑H : Set (ι → α)) := by
    intro u hu u' hu' he
    funext k
    by_cases hki : k = i
    · subst k
      exact he
    by_cases hk : k ∈ D
    · exact (fixed u hu k hk).trans (fixed u' hu' k hk).symm
    obtain ⟨y,_,rfl⟩ := mem_image.mp (mem_filter.mp hu).1
    obtain ⟨y',_,rfl⟩ := mem_image.mp (mem_filter.mp hu').1
    simp [keep,hki,hk]
  have hs : H.image (fun u => u i) ⊆ after S j i (v j) := by
    intro b hb
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hb
    have hj' := fixed u hu j hj
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (mem_filter.mp hu).1
    exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,by simpa [keep,hj] using hj'⟩,by simp [keep]⟩
  have hm : ∑ u ∈ H, w i (u i) ≤ C := by
    have hsum := (sum_le_sum_of_subset_of_nonneg (f := w i) hs
      (fun _ _ _ => hw _ _)).trans (hC (v j))
    rw [sum_image hinj] at hsum
    exact hsum
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (prod_nonneg fun _ _ => hw _ _))
  rw [mul_sum]
  refine (sum_congr rfl fun u hu => ?_).le
  rw [prod_insert hi,mul_comm]
  exact congrArg (· * w i (u i)) (prod_congr rfl fun k hk =>
    congrArg (w k) (fixed u hu k hk))

def Crosses (E : ι → ι → Prop) : Prop :=
  ∀ D : Finset ι, D.Nonempty → D ≠ univ → ∃ j ∈ D, ∃ i ∉ D, E j i

theorem grow (hw : ∀ i a, 0 ≤ w i a)
    (E : ι → ι → Prop) (he : Crosses E) (C : ι → ℝ) (hc : ∀ i, 0 ≤ C i)
    (D : Finset ι) (hD : D.Nonempty)
    (hC : ∀ j i, E j i → i ∉ D → ∀ a, ∑ b ∈ after S j i a, w i b ≤ C i) :
    (∑ u ∈ S, ∏ i, w i (u i)) ≤ price S w x D * ∏ i ∈ univ \ D, C i := by
  generalize hn : (univ \ D).card = n
  induction n using Nat.strong_induction_on generalizing D with
  | ind n ih =>
    by_cases ht : D = univ
    · subst D
      have hk : keep x (univ : Finset ι) = id := by funext u i; simp [keep]
      simp [price,hk]
    obtain ⟨j,hj,i,hi,hji⟩ := he D hD ht
    have hm : i ∈ univ \ D := mem_sdiff.mpr ⟨mem_univ _,hi⟩
    have hdiff : univ \ insert i D = (univ \ D).erase i := by
      ext a
      simp [not_or]
    have hlt : (univ \ insert i D).card < n := by
      rw [hdiff,← hn]
      exact card_erase_lt_of_mem hm
    refine (ih _ hlt _ (insert_nonempty i D)
      (fun a b hab hb => hC a b hab (fun h => hb (mem_insert_of_mem h))) rfl).trans ?_
    rw [hdiff,← mul_prod_erase _ C hm,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (extend S w x hw hj hi (hC j i hji hi))
      (prod_nonneg fun _ _ => hc _)

theorem price_one (j : ι) :
    price S w x {j} = ∑ a ∈ S.image (fun u => u j), w j a := by
  let T := S.image (keep x {j})
  have hi : T.image (fun u => u j) = S.image (fun u => u j) := by
    unfold T
    rw [image_image]
    refine image_congr (fun u _ => ?_)
    simp [keep]
  have he : Set.InjOn (fun u : ι → α => u j) (↑T : Set (ι → α)) := by
    intro u hu v hv h
    funext i
    by_cases hij : i = j
    · subst i
      exact h
    obtain ⟨u',_,rfl⟩ := mem_image.mp hu
    obtain ⟨v',_,rfl⟩ := mem_image.mp hv
    simp [keep,hij]
  rw [← hi,sum_image he]
  simp only [price,prod_singleton,T]

theorem price_pair {j i : ι} (hne : j ≠ i) :
    price S w x {j,i} = ∑ p ∈ S.image (fun u => (u j,u i)), w j p.1 * w i p.2 := by
  let T := S.image (keep x {j,i})
  have hi : T.image (fun u => (u j,u i)) = S.image (fun u => (u j,u i)) := by
    unfold T
    rw [image_image]
    refine image_congr (fun u _ => ?_)
    simp [keep]
  have he : Set.InjOn (fun u : ι → α => (u j,u i)) (↑T : Set (ι → α)) := by
    intro u hu v hv h
    funext k
    by_cases hj : k = j
    · subst k
      exact (Prod.mk.inj h).1
    by_cases hi : k = i
    · subst k
      exact (Prod.mk.inj h).2
    obtain ⟨u',_,rfl⟩ := mem_image.mp hu
    obtain ⟨v',_,rfl⟩ := mem_image.mp hv
    simp [keep,hj,hi]
  rw [← hi,sum_image he]
  simp only [price,prod_insert (show j ∉ ({i} : Finset ι) by simp [hne]),prod_singleton,T]

theorem step_crosses (k : ℕ) :
    Crosses (fun j i : Fin (k+1) => ArrowForest.step 0 j = i) := by
  intro D hd hne
  by_contra! hn
  have closed (j) (hj : j ∈ D) : ArrowForest.step 0 j ∈ D := by
    by_contra h
    exact hn j hj _ h rfl
  have hl : Fin.last k ∈ D := by
    let j := D.max' hd
    have hj : j ∈ D := D.max'_mem hd
    by_cases h : j.val < k
    · have hle : ArrowForest.step 0 j ≤ j := D.le_max' _ (closed j hj)
      simp [ArrowForest.step,h,Fin.le_def] at hle
    · have hj' : j = Fin.last k := Fin.ext (by rw [Fin.val_last]; omega)
      rwa [← hj']
  apply hne
  refine eq_univ_of_forall fun i => Fin.induction (motive := fun i => i ∈ D) ?_ ?_ i
  · simpa [ArrowForest.step] using closed (Fin.last k) hl
  · intro j ih
    have hs : ArrowForest.step 0 j.castSucc = j.succ :=
      Fin.ext (by simp [ArrowForest.step,j.isLt])
    rw [← hs]
    exact closed j.castSucc ih

theorem Crosses.reverse {E : ι → ι → Prop} (he : Crosses E) :
    Crosses (fun i j => E j i) := by
  intro D hd hne
  have hd' : (univ \ D).Nonempty := by
    by_contra hn
    have hh := sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp hn)
    exact hne (Subset.antisymm (subset_univ _) hh)
  have hne' : univ \ D ≠ univ := by
    intro h
    obtain ⟨a,ha⟩ := hd
    exact (mem_sdiff.mp (show a ∈ univ \ D by rw [h]; exact mem_univ _)).2 ha
  obtain ⟨j,hj,i,hi,hij⟩ := he _ hd' hne'
  exact ⟨i,by simpa using hi,j,(mem_sdiff.mp hj).2,hij⟩


/-- Sum an arbitrarily constrained cycle from an arbitrary nonempty
anchor. The two prices need to agree only on the anchor itself. -/
theorem pin (w' : ι → α → ℝ) (W : (ι → α) → ℝ)
    (hw : ∀ i a, 0 ≤ w i a) (hw' : ∀ i a, 0 ≤ w' i a)
    (hW : ∀ u ∈ S, W u ^ 2 ≤ (∏ i, w i (u i)) * ∏ i, w' i (u i))
    (E : ι → ι → Prop) (he : Crosses E) (C R : ι → ℝ)
    (hc : ∀ i, 0 ≤ C i) (hr : ∀ i, 0 ≤ R i)
    (D : Finset ι) (hD : D.Nonempty)
    (hC : ∀ j i, E j i → i ∉ D → ∀ a, ∑ b ∈ after S j i a, w i b ≤ C i)
    (hR : ∀ j i, E j i → j ∉ D → ∀ b, ∑ a ∈ after S i j b, w' j a ≤ R j)
    (hv : ∀ i ∈ D, w' i = w i) :
    (∑ u ∈ S, W u) ≤ price S w x D *
        Real.sqrt ((∏ r ∈ univ \ D, C r) * (∏ r ∈ univ \ D, R r)) := by
  have h₁ := grow S w x hw E he C hc D hD hC
  have h₂ := grow S w' x hw' _ he.reverse R hr D hD (fun i j => hR j i)
  have hp : price S w' x D = price S w x D := by
    unfold price
    exact sum_congr rfl fun u _ => prod_congr rfl fun i hi => congrFun (hv i hi) _
  rw [hp] at h₂
  have h0 : 0 ≤ price S w x D := sum_nonneg fun _ _ => prod_nonneg fun _ _ => hw _ _
  apply le_of_sq_le_sq _ (mul_nonneg h0 (Real.sqrt_nonneg _))
  rw [mul_pow,Real.sq_sqrt (mul_nonneg (prod_nonneg fun _ _ => hc _)
    (prod_nonneg fun _ _ => hr _)),sq (price S w x D)]
  have hn (u : ι → α) (_ : u ∈ S) : 0 ≤ ∏ i, w i (u i) := prod_nonneg fun _ _ => hw _ _
  have hn' (u : ι → α) (_ : u ∈ S) : 0 ≤ ∏ i, w' i (u i) := prod_nonneg fun _ _ => hw' _ _
  refine (sum_sq_le_sum_mul_sum_of_sq_le_mul S hn hn' hW).trans ?_
  exact (mul_le_mul h₁ h₂ (sum_nonneg hn') ((sum_nonneg hn).trans h₁)).trans_eq
    (mul_mul_mul_comm _ _ _ _)

end CritFPTAS.CA1V2J.P16.P16K3.G6
end
