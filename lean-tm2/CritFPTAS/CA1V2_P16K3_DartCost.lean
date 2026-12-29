import CritFPTAS.CA1V2_P16K2_P3dartS_cx_Geometry

/-! Taking the geometric mean of the two endpoint estimates needs
only the combined mass of the two distinct rows. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Arrow
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16
open P16K2Skeptic.DartCX
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem two_sided_decay {A B c X : ℝ} {M m n : ℕ}
    (hX : 0 ≤ X) (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 ≤ c) (h : m + n ≤ M)
    (hu : X ≤ A * Real.exp (-c * ((M - m : ℕ) : ℝ)))
    (hv : X ≤ B * Real.exp (-c * ((M - n : ℕ) : ℝ))) :
    X ≤ Real.sqrt (A * B) * Real.exp (-c * M / 2) := by
  have hm : (M : ℝ) ≤ ((M - m : ℕ) : ℝ) + ((M - n : ℕ) : ℝ) := by
    exact_mod_cast (show M ≤ M - m + (M - n) by omega)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (mul_nonneg hA hB),sq X,sq (Real.exp _),← Real.exp_add]
  refine (mul_le_mul hu hv hX (hX.trans hu)).trans ?_
  rw [mul_mul_mul_comm,← Real.exp_add,← mul_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    ((mul_le_mul_of_nonpos_left hm (neg_nonpos.mpr hc)).trans_eq (by ring))) (mul_nonneg hA hB)

section Sums
variable {ι α β : Type*}

theorem weighted_hub (S : Finset ι) (T : ι → Finset α)
    (q : ι → ℝ) (f w g : ι → α → ℝ)
    (hq : ∀ i ∈ S, 0 ≤ q i)
    (hcover : ∀ i ∈ S, q i ≤ ∑ a ∈ T i, f i a)
    (hw : ∀ i ∈ S, ∀ a ∈ T i, 0 ≤ w i a)
    (hg : ∀ i ∈ S, ∀ a ∈ T i, 0 ≤ g i a)
    (hfg : ∀ i ∈ S, ∀ a ∈ T i, f i a ^ 2 ≤ w i a * g i a)
    (hw' : ∀ i ∈ S, ∑ a ∈ T i, w i a ≤ 1) :
    ∑ i ∈ S, q i ^ 2 ≤ ∑ i ∈ S, ∑ a ∈ T i, g i a := by
  refine sum_le_sum fun i hi => (pow_le_pow_left₀ (hq i hi) (hcover i hi) 2).trans ?_
  exact (sum_sq_le_sum_mul_sum_of_sq_le_mul (T i) (r := f i) (f := w i) (g := g i)
    (hw i hi) (hg i hi) (hfg i hi)).trans
    (mul_le_of_le_one_left (sum_nonneg (hg i hi)) (hw' i hi))

/-- The two coverings may have unrelated local labels and different
nonnegative point prices. The squared load is on the same dart family. -/
theorem two_sided_hub (S : Finset ι) (T : ι → Finset α) (U : ι → Finset β)
    (q : ι → ℝ) (f w g : ι → α → ℝ) (f' w' g' : ι → β → ℝ)
    {A B c : ℝ} {M m n : ℕ}
    (hq : ∀ i ∈ S, 0 ≤ q i)
    (ht : ∀ i ∈ S, q i ≤ ∑ a ∈ T i, f i a)
    (hu : ∀ i ∈ S, q i ≤ ∑ b ∈ U i, f' i b)
    (hw : ∀ i ∈ S, ∀ a ∈ T i, 0 ≤ w i a)
    (hw' : ∀ i ∈ S, ∀ b ∈ U i, 0 ≤ w' i b)
    (hg : ∀ i ∈ S, ∀ a ∈ T i, 0 ≤ g i a)
    (hg' : ∀ i ∈ S, ∀ b ∈ U i, 0 ≤ g' i b)
    (hfg : ∀ i ∈ S, ∀ a ∈ T i, f i a ^ 2 ≤ w i a * g i a)
    (hfg' : ∀ i ∈ S, ∀ b ∈ U i, f' i b ^ 2 ≤ w' i b * g' i b)
    (hwt : ∀ i ∈ S, ∑ a ∈ T i, w i a ≤ 1)
    (hwu : ∀ i ∈ S, ∑ b ∈ U i, w' i b ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 ≤ c) (h : m + n ≤ M)
    (h1 : ∑ i ∈ S, ∑ a ∈ T i, g i a ≤ A * Real.exp (-c * ((M - m : ℕ) : ℝ)))
    (h2 : ∑ i ∈ S, ∑ b ∈ U i, g' i b ≤ B * Real.exp (-c * ((M - n : ℕ) : ℝ))) :
    ∑ i ∈ S, q i ^ 2 ≤ Real.sqrt (A * B) * Real.exp (-c * M / 2) :=
  two_sided_decay (sum_nonneg fun i _ => sq_nonneg (q i)) hA hB hc h
    ((weighted_hub S T q f w g hq ht hw hg hfg hwt).trans h1)
    ((weighted_hub S U q f' w' g' hq hu hw' hg' hfg' hwu).trans h2)

end Sums

section Columns
variable {d : ℕ} (hd : 2 ≤ d) (x : Instc d) (w : Word d x.t) (hw : x.P.live w)
  (S : Finset (D8.Dart x)) (Q : D8.Dart x → ℝ)
include hd hw

/-- Fixed arm length. The column includes both endpoints of a dart and
all paths passing the relaxed cap used for the incoming test. -/
theorem dart_column (s : ℕ) (F : D8.Dart x → Key x → ℝ)
    (hQ : ∀ q ∈ S, 0 ≤ Q q)
    (hf : ∀ q ∈ S, Q q ≤ ∑ a ∈ inKeys x w s q, F q a) :
    ∑ q ∈ S, Q q ^ 2 ≤ inPrice d s *
      ((d : ℝ)^s * ∑ q ∈ S, ∑ a ∈ inKeys x w s q, F q a ^ 2) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun q hq => (pow_le_pow_left₀ (hQ q hq) (hf q hq) 2).trans ?_
  have h (a : Key x) (_ : a ∈ inKeys x w s q) :
      F q a ^ 2 ≤ nominal d s * ((d : ℝ)^s * F q a ^ 2) := by
    rw [nominal,inv_pow,← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hd'.ne'),one_mul]
  have ht (a : Key x) (_ : a ∈ inKeys x w s q) : 0 ≤ (d : ℝ)^s * F q a ^ 2 := by positivity
  refine (sum_sq_le_sum_mul_sum_of_sq_le_mul _ (r := F q)
    (f := fun _ => nominal d s) (g := fun a => (d : ℝ)^s * F q a ^ 2)
    (fun _ _ => nominal_nn _ _) ht h).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_right (in_column hd x w hw s q) (by positivity)

/-- The input and output columns can have different arm lengths. Here
m and n refer to the full costs of their rows. -/
theorem dart_columns (r s : ℕ) (F G : D8.Dart x → Key x → ℝ)
    {A B c : ℝ} {M m n : ℕ}
    (hQ : ∀ q ∈ S, 0 ≤ Q q)
    (hf : ∀ q ∈ S, Q q ≤ ∑ a ∈ inKeys x w r q, F q a)
    (hg : ∀ q ∈ S, Q q ≤ ∑ b ∈ inKeys x w s q, G q b)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 ≤ c) (h : m + n ≤ M)
    (h1 : (d : ℝ)^r * (∑ q ∈ S, ∑ a ∈ inKeys x w r q, F q a ^ 2) ≤
      A * Real.exp (-c * ((M - m : ℕ) : ℝ)))
    (h2 : (d : ℝ)^s * (∑ q ∈ S, ∑ b ∈ inKeys x w s q, G q b ^ 2) ≤
      B * Real.exp (-c * ((M - n : ℕ) : ℝ))) :
    ∑ q ∈ S, Q q ^ 2 ≤ Real.sqrt (inPrice d r * A * (inPrice d s * B)) *
      Real.exp (-c * M / 2) := by
  refine two_sided_decay (sum_nonneg fun q _ => sq_nonneg (Q q))
    (mul_nonneg (inPrice_nn _ _) hA) (mul_nonneg (inPrice_nn _ _) hB) hc h ?_ ?_
  · rw [mul_assoc]
    exact (dart_column hd x w hw S Q r F hQ hf).trans
      (mul_le_mul_of_nonneg_left h1 (inPrice_nn _ _))
  · rw [mul_assoc]
    exact (dart_column hd x w hw S Q s G hQ hg).trans
      (mul_le_mul_of_nonneg_left h2 (inPrice_nn _ _))

end Columns
end CritFPTAS.CA1V2J.P16.P16K3.Arrow
end
