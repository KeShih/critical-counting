import CritFPTAS.CA1V2_P16K3_Arrow

/-! Components with a wall use their first moment. All other components
use the square of the load at a fixed time. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K2Skeptic.DartCX.Cluster
open Finset
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 550000

def fee (t u v : ℝ) := (u / t)^2 + v / t

lemma fee_nn {t u v : ℝ} (ht : 0 < t) (hv : 0 ≤ v) : 0 ≤ fee t u v :=
  add_nonneg (sq_nonneg _) (div_nonneg hv ht.le)

lemma fee_bound {t u v : ℝ} (ht : 0 < t) :
    (u + v) * Real.exp (-(fee t u v)) ≤ t := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_comm t]
  apply (div_le_iff₀ ht).mp
  refine le_trans ?_ (Real.add_one_le_exp _)
  rw [add_div,fee]
  linarith only [sq_nonneg (u / t - 1/2 : ℝ)]

lemma fee_sq {t u v y : ℝ} (ht : 0 < t) (hv : 0 ≤ v)
    (hy : 0 ≤ y) (hle : y ≤ t) (hub : y ≤ u + v) :
    y^2 ≤ 2*t^2 * fee t u v := by
  have he : 2*t^2 * fee t u v = 2 * u^2 + 2 * t * v := by
    unfold fee
    field_simp
  rw [he]
  nlinarith only [mul_le_mul_of_nonneg_right hle hv, mul_le_mul_of_nonneg_right hub hy,
    sq_nonneg (y - u),sq_nonneg u]

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι] [Fintype ι]
  (w : α → ℝ) (f : α → Finset ι) (R : α → α → Prop) (G : Finset (Finset α)) (q : ℝ)
  (g : α → Finset ι)

theorem mixed_discount (N : ℕ)
    (hsym : ∀ u v, R u v → R v u) (hw : ∀ u, 0 ≤ w u) (hq : 1 < q)
    (hG : ∀ S ∈ G, S.Nonempty ∧ Joined f S ∧ ¬ Linked R S)
    (hg : ∀ B ∈ blocks R G, B.biUnion f ⊆ B.biUnion g)
    (hsub : ∀ S ∈ G, S.biUnion g ⊆ S.biUnion f)
    (hcnt : ∀ S ∈ G, ∀ i, (S.filter (fun u => i ∈ g u)).card ≤ N)
    (A B : ι → ℝ) (hB : ∀ i, 0 ≤ B i) (hab : ∀ i, load w f R G q i ≤ A i + B i) :
    ∃ H : ι → ℝ, (∀ i, 0 ≤ H i) ∧
      (∑ i, H i) + (∑ S ∈ G, wt w S * Real.exp (-(∑ i ∈ S.biUnion f, H i))) ≤
        ((N : ℝ) + 2*(q-1)^2) * ∑ i, fee (q-1) (A i) (B i) := by
  let p := load w f R G q
  let h := fun i => fee (q-1) (A i) (B i)
  have hh (i) : 0 ≤ h i := fee_nn (sub_pos.mpr hq) (hB i)
  have hs : 0 < q - 1 := sub_pos.mpr hq
  have hq0 := zero_le_one.trans hq.le
  have hp (i) : 0 ≤ p i := load_nonneg w f R G q hw hq0 i
  let v := reduced w g h
  have hv (u) : 0 ≤ v u := mul_nonneg (hw u) (Real.exp_pos _).le
  have hu (i) : load v f R G q i ≤ p i * Real.exp (-h i) :=
    load_reduced w f R G q g hw hq0 hg h hh i
  have hload : AtSites v f R G q := by
    intro i
    refine (hu i).trans ?_
    exact (mul_le_mul_of_nonneg_right (hab i) (Real.exp_pos _).le).trans (fee_bound hs)
  have hvp (i) : load v f R G q i ≤ p i := (hu i).trans
    (mul_le_of_le_one_right (hp i) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hh i))))
  have htot : ∑ S ∈ G, wt w S * Real.exp (-(∑ i ∈ S.biUnion f, (N : ℝ) * h i)) ≤
      ∑ i, 2*(q-1)^2 * h i := by
    refine le_trans ?_ ((pair_sum v f R G q hsym hv hq.le hload hG).trans
      (sum_le_sum fun i _ => fee_sq hs (hB i) (load_nonneg v f R G q hv hq0 i)
        (hload i) ((hvp i).trans (hab i))))
    refine sum_le_sum fun S hS => ?_
    change _ ≤ wt (reduced w g h) S
    rw [wt_reduced]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (neg_le_neg (cost_overlap f g N h hh S (hsub S hS) (hcnt S hS)))) (wt_nonneg w hw S)
  refine ⟨fun i => (N : ℝ) * h i,fun i => mul_nonneg (by positivity) (hh i),?_⟩

  rw [add_mul,Finset.mul_sum,Finset.mul_sum]
  exact add_le_add le_rfl htot

end CritFPTAS.CA1V2J.P16.P16K2Skeptic.DartCX.Cluster
end
