import CriticalCounting.Walks.Prop31.FC.MIter
import CriticalCounting.Walks.Prop31.FC.Fit

/-!
# FC/MLifted: lifted analytic functions on unions of disjoint ranges (review R-B2, M1: FC.8′, FC.9′)

Lane L7 of the Prop 3.1 campaign. Review R-B2, MAJOR M1 (fix FC.4′–FC.9′). Paper
(`critical-counting-walks.tex`), §8, end of "Joining two paths": "Disjoint contours and
(eq:trial) bound the lifted conversion factors."

Setting: as FC.0 (`Lifted.lean`), but the real input `z l a` lies in a finite union of intervals
`[lo l k, hi l k]` (`k : Fin (m l)`) with gaps `> 2ρ` (`Sep lo hi ρ`), and `κ` is holomorphic on an
open set containing every product of the `ρ`-rectangles around these intervals (`mRect`), e.g.
`({0} ∪ [Y_min, A₀])²` with a function that is `0` near `(0, 0)` and `1/m` elsewhere.

* `inner_liftCLM_eq_mInt` (**FC.8′(i)**): Cauchy representation over the multi-contour.
* `mlifted_fun_bounds` (**FC.8′(iii)**): `‖κ(Z̃)‖ ≤ mK0 M`, `‖κ(Z̃) − κ(Z)‖ ≤ mK1 M γ`, with
  `mK0 = ∏_l (Σ_k (2 (hi l k − lo l k) + 8ρ)) / (πρ)`, `mK1 = (N/ρ) mK0`.
* `mlifted_fun_bound_iv` (**FC.8′(iv)**): `‖κ(Z̃)‖ ≤ max_a |κ(z(a))| + mK1 M γ`.
* `exists_mRect_subset` (**FC.9′**): an open set containing every product box of intervals contains
  `mRect lo hi ρ` for all `ρ ≤ ρ_U`, some `ρ_U ∈ (0, 1]`.

## Deviations

* `0 ≤ M` is assumed (it cannot be derived from the contour bound when some coordinate has no
  interval).
-/

noncomputable section

namespace CriticalCounting.Walks.Prop31.FC

open Complex Set CriticalCounting.Nonlinear ComplexConjugate
open scoped Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} {m : Fin N → ℕ}

/-- `mK₀ = ∏_l |Γ_l| / (πρ)`, `|Γ_l| = Σ_k (2 (hi l k − lo l k) + 8ρ)`. -/
def mK0 (lo hi : (l : Fin N) → Fin (m l) → ℝ) (ρ : ℝ) : ℝ :=
  ∏ l, (∑ k, (2 * (hi l k - lo l k) + 8 * ρ)) / (Real.pi * ρ)

/-- `mK₁ = (N/ρ) mK₀`. -/
def mK1 (lo hi : (l : Fin N) → Fin (m l) → ℝ) (ρ : ℝ) : ℝ := N / ρ * mK0 lo hi ρ

lemma mK0_nonneg {lo hi : (l : Fin N) → Fin (m l) → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hlh : ∀ l k, lo l k ≤ hi l k) : 0 ≤ mK0 lo hi ρ :=
  Finset.prod_nonneg fun l _ => div_nonneg
    (Finset.sum_nonneg fun k _ => by linarith [hlh l k]) (by positivity)

lemma mK1_nonneg {lo hi : (l : Fin N) → Fin (m l) → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hlh : ∀ l k, lo l k ≤ hi l k) : 0 ≤ mK1 lo hi ρ :=
  mul_nonneg (div_nonneg (Nat.cast_nonneg _) hρ) (mK0_nonneg hρ hlh)

lemma continuousOn_prod_inv' {S : Set (Fin N → ℂ)} {y : Fin N → ℂ}
    (hy : ∀ ζ ∈ S, ∀ l, ζ l ≠ y l) :
    ContinuousOn (fun ζ : Fin N → ℂ => ∏ l, (ζ l - y l)⁻¹) S := by
  refine continuousOn_finsetProd _ fun l _ => ?_
  exact ((continuous_apply l).continuousOn.sub continuousOn_const).inv₀ fun ζ hζ =>
    sub_ne_zero.mpr (hy ζ hζ l)

/-- On the contour product, `ζ_l` stays at distance `≥ ρ` from all real inputs. -/
lemma dist_mBdry {lo hi : (l : Fin N) → Fin (m l) → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hlh : ∀ l k, lo l k ≤ hi l k) (hsep : Sep lo hi ρ) {ζ : Fin N → ℂ}
    (hζ : ζ ∈ mBdry lo hi ρ) (l : Fin N) {x : ℝ} (hx : ∃ k, x ∈ Icc (lo l k) (hi l k)) :
    ρ ≤ ‖ζ l - x‖ := by
  obtain ⟨k, hk⟩ := mem_iUnion.mp hζ
  obtain ⟨k', hk'⟩ := hx
  exact le_norm_sub_of_mem_mbdry hρ hlh hsep (hk l (mem_univ l)) hk'

variable (Ψ : EuclideanSpace ℂ ι ≃L[ℂ] EuclideanSpace ℂ ι)

lemma continuousOn_inner_lift' {S : Set (Fin N → ℂ)} (w : Fin N → ι → ℂ)
    (hw : ∀ ζ ∈ S, ∀ l a, ζ l ≠ w l a) (u v : EuclideanSpace ℂ ι) :
    ContinuousOn (fun ζ : Fin N → ℂ =>
      inner ℂ v (liftCLM Ψ (fun a => ∏ l, (ζ l - w l a)⁻¹) u)) S := by
  simp_rw [inner_liftCLM]
  exact continuousOn_finsetSum _ fun a _ =>
    continuousOn_const.mul ((continuousOn_prod_inv' (fun ζ hζ l => hw ζ hζ l a)).mul
      continuousOn_const)

/-- **FC.8′(i)** (Cauchy representation over the multi-contour). -/
theorem inner_liftCLM_eq_mInt {lo hi : (l : Fin N) → Fin (m l) → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hlh : ∀ l k, lo l k ≤ hi l k) (hsep : Sep lo hi ρ) {κ : (Fin N → ℂ) → ℂ}
    {U : Set (Fin N → ℂ)} (hU : IsOpen U) (hRU : mRect lo hi ρ ⊆ U)
    (hκ : DifferentiableOn ℂ κ U) (w : Fin N → ι → ℂ)
    (hw : ∀ l a, ∃ k, InOpenRect (cLo (lo l k) ρ) (cHi (hi l k) ρ) (w l a))
    (hκc : ContinuousOn κ (mBdry lo hi ρ))
    (hne : ∀ ζ ∈ mBdry lo hi ρ, ∀ l a, ζ l ≠ w l a) (u v : EuclideanSpace ℂ ι) :
    inner ℂ v (liftCLM Ψ (fun a => κ (fun l => w l a)) u) =
      ((2 * Real.pi * I) ^ N)⁻¹ * mInt lo hi ρ
        (fun ζ => κ ζ * inner ℂ v (liftCLM Ψ (fun a => ∏ l, (ζ l - w l a)⁻¹) u)) := by
  set c : ι → ℂ := fun a =>
    conj ((ContinuousLinearMap.adjoint (Ψ : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) v) a) *
      (Ψ.symm u) a with hc
  have hpt : ∀ a, κ (fun l => w l a) = ((2 * Real.pi * I) ^ N)⁻¹ *
      mInt lo hi ρ (fun ζ => κ ζ * ∏ l, (ζ l - w l a)⁻¹) := by
    intro a
    choose k0 hk0 using fun l => hw l a
    rw [mInt_cauchy hρ hlh hsep hU hRU hκ k0 hk0, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ (by simp [Real.pi_ne_zero])), one_mul]
  have hfun : (fun ζ => κ ζ * inner ℂ v (liftCLM Ψ (fun a => ∏ l, (ζ l - w l a)⁻¹) u)) =
      fun ζ => ∑ a, c a * (κ ζ * ∏ l, (ζ l - w l a)⁻¹) := by
    funext ζ
    rw [inner_liftCLM, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by simp only [hc]; ring
  have hs : mInt lo hi ρ (fun ζ => ∑ a, c a * (κ ζ * ∏ l, (ζ l - w l a)⁻¹)) =
      ∑ a, mInt lo hi ρ (fun ζ => c a * (κ ζ * ∏ l, (ζ l - w l a)⁻¹)) :=
    mInt_sum _ (fun a ζ => c a * (κ ζ * ∏ l, (ζ l - w l a)⁻¹)) fun a _ =>
      continuousOn_const.mul (hκc.mul (continuousOn_prod_inv' fun ζ hζ l => hne ζ hζ l a))
  rw [hfun, hs]
  simp_rw [mInt_const_mul, inner_liftCLM, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hpt a]
  simp only [hc]
  ring

/-- **FC.8′(iii)** (lifted analytic functions on unions of disjoint ranges). -/
theorem mlifted_fun_bounds {lo hi : (l : Fin N) → Fin (m l) → ℝ} {ρ γ M : ℝ} (hρ : 0 < ρ)
    (hγ : γ ≤ ρ / 2) (hM0 : 0 ≤ M) (hlh : ∀ l k, lo l k ≤ hi l k) (hsep : Sep lo hi ρ)
    (z : Fin N → ι → ℝ) (w : Fin N → ι → ℂ) (hz : ∀ l a, ∃ k, z l a ∈ Icc (lo l k) (hi l k))
    (hzw : ∀ l, ‖liftCLM Ψ (w l) - diagCLM (fun a => (z l a : ℂ))‖ ≤ γ)
    {κ : (Fin N → ℂ) → ℂ} {U : Set (Fin N → ℂ)} (hU : IsOpen U) (hRU : mRect lo hi ρ ⊆ U)
    (hκ : DifferentiableOn ℂ κ U) (hM : ∀ ζ ∈ mBdry lo hi ρ, ‖κ ζ‖ ≤ M) :
    ‖liftCLM Ψ (fun a => κ (fun l => w l a))‖ ≤ mK0 lo hi ρ * M ∧
      ‖liftCLM Ψ (fun a => κ (fun l => w l a)) - diagCLM (fun a => κ (fun l => (z l a : ℂ)))‖
        ≤ mK1 lo hi ρ * M * γ := by
  have hγρ : γ < ρ := by linarith
  have hw : ∀ l a, ∃ k, InOpenRect (cLo (lo l k) ρ) (cHi (hi l k) ρ) (w l a) := by
    intro l a
    obtain ⟨b, hb⟩ := exists_near_of_lift Ψ _ _ (hzw l) a
    obtain ⟨k, hk⟩ := hz l b
    exact ⟨k, inOpenRect_of_near hγρ hk hb⟩
  have hzo : ∀ l a, ∃ k, InOpenRect (cLo (lo l k) ρ) (cHi (hi l k) ρ) ((z l a : ℂ)) := by
    intro l a
    obtain ⟨k, hk⟩ := hz l a
    exact ⟨k, inOpenRect_of_near (γ := 0) hρ hk (by simp)⟩
  have hd : ∀ ζ ∈ mBdry lo hi ρ, ∀ l b, ρ ≤ ‖ζ l - (z l b : ℂ)‖ := fun ζ hζ l b =>
    dist_mBdry hρ.le hlh hsep hζ l (hz l b)
  have hnew : ∀ ζ ∈ mBdry lo hi ρ, ∀ l a, ζ l ≠ w l a := by
    intro ζ hζ l a h
    obtain ⟨b, hb⟩ := exists_near_of_lift Ψ _ _ (hzw l) a
    have := hd ζ hζ l b
    rw [h] at this; linarith
  have hnez : ∀ ζ ∈ mBdry lo hi ρ, ∀ l a, ζ l ≠ (z l a : ℂ) := by
    intro ζ hζ l a h
    have := hd ζ hζ l a
    rw [h, sub_self, norm_zero] at this; linarith
  have hbdry : mBdry lo hi ρ ⊆ U := by
    intro ζ hζ
    obtain ⟨k, hk⟩ := mem_iUnion.mp hζ
    apply hRU
    refine mem_iUnion.mpr ⟨k, ?_⟩
    rw [← rectPiV_corners hρ.le (fun l => hlh l (k l))]
    exact bdryPiV_subset_rectPiV _ _ hk
  have hκc : ContinuousOn κ (mBdry lo hi ρ) := hκ.continuousOn.mono hbdry
  have hres : ∀ ζ ∈ mBdry lo hi ρ,
      ‖liftCLM Ψ (fun a => ∏ l, (ζ l - w l a)⁻¹)‖ ≤ (2 / ρ) ^ N ∧
      ‖liftCLM Ψ (fun a => ∏ l, (ζ l - w l a)⁻¹) - diagCLM (fun a => ∏ l, (ζ l - (z l a : ℂ))⁻¹)‖
        ≤ N * (2 / ρ) ^ (N - 1) * (2 * γ / ρ ^ 2) := by
    intro ζ hζ
    have hR := fun l => resolvent_bounds Ψ (fun a => (z l a : ℂ)) (w l) hρ hγ (hzw l)
      (hd ζ hζ l)
    exact prod_lift_bounds Ψ N (fun l a => (ζ l - w l a)⁻¹) (fun l a => (ζ l - (z l a : ℂ))⁻¹)
      (by positivity) (fun l => (hR l).2.1)
      (fun l => (hR l).2.2.1.trans (div_le_div_of_nonneg_right (by norm_num) hρ.le))
      (fun l => (hR l).2.2.2)
  have hK0 : mK0 lo hi ρ = ((2 * Real.pi) ^ N)⁻¹ * (2 / ρ) ^ N *
      ∏ l, ∑ k, (2 * (hi l k - lo l k) + 8 * ρ) := by
    have hπ := Real.pi_pos
    have hρ0 : ρ ≠ 0 := hρ.ne'
    rw [show ((2 * Real.pi) ^ N)⁻¹ * (2 / ρ) ^ N * ∏ l, ∑ k, (2 * (hi l k - lo l k) + 8 * ρ) =
        ∏ l, ((2 * Real.pi)⁻¹ * (2 / ρ) * ∑ k, (2 * (hi l k - lo l k) + 8 * ρ)) by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, inv_pow]]
    unfold mK0
    refine Finset.prod_congr rfl fun l _ => ?_
    field_simp
  have hpow : (N : ℝ) * (2 / ρ) ^ (N - 1) * (2 / ρ ^ 2) = N / ρ * (2 / ρ) ^ N := by
    rcases N with _ | N
    · simp
    · simp only [Nat.add_sub_cancel]; rw [pow_succ]; ring
  have hrep := inner_liftCLM_eq_mInt Ψ hρ.le hlh hsep hU hRU hκ w hw hκc hnew
  have hrep2 := inner_liftCLM_eq_mInt (ContinuousLinearEquiv.refl ℂ _) hρ.le hlh hsep hU hRU hκ
    (fun l a => (z l a : ℂ)) hzo hκc hnez
  simp only [liftCLM_refl] at hrep2
  constructor
  · refine opNorm_le_of_inner_le (mul_nonneg (mK0_nonneg hρ.le hlh) hM0) fun u v => ?_
    rw [hrep u v, norm_mul, norm_two_pi_I_pow_inv]
    have hb := norm_mInt_le hρ.le hlh
      (G := fun ζ => κ ζ * inner ℂ v (liftCLM Ψ (fun a => ∏ l, (ζ l - w l a)⁻¹) u))
      (B := M * ((2 / ρ) ^ N * ‖v‖ * ‖u‖)) (fun ζ hζ => by
        rw [norm_mul]
        refine mul_le_mul (hM ζ hζ) ?_ (norm_nonneg _) hM0
        calc ‖inner ℂ v (liftCLM Ψ (fun a => ∏ l, (ζ l - w l a)⁻¹) u)‖
            ≤ ‖v‖ * ‖liftCLM Ψ (fun a => ∏ l, (ζ l - w l a)⁻¹) u‖ := norm_inner_le_norm _ _
          _ ≤ ‖v‖ * (‖liftCLM Ψ (fun a => ∏ l, (ζ l - w l a)⁻¹)‖ * ‖u‖) := by
              gcongr; exact ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖v‖ * ((2 / ρ) ^ N * ‖u‖) := by gcongr; exact (hres ζ hζ).1
          _ = (2 / ρ) ^ N * ‖v‖ * ‖u‖ := by ring)
    calc ((2 * Real.pi) ^ N)⁻¹ * ‖mInt lo hi ρ (fun ζ => κ ζ *
          inner ℂ v (liftCLM Ψ (fun a => ∏ l, (ζ l - w l a)⁻¹) u))‖
        ≤ ((2 * Real.pi) ^ N)⁻¹ * (M * ((2 / ρ) ^ N * ‖v‖ * ‖u‖) *
            ∏ l, ∑ k, (2 * (hi l k - lo l k) + 8 * ρ)) := by gcongr
      _ = mK0 lo hi ρ * M * ‖v‖ * ‖u‖ := by rw [hK0]; ring
  · have hC : 0 ≤ mK1 lo hi ρ * M * γ := by
      rcases N with _ | N
      · simp [mK1]
      · exact mul_nonneg (mul_nonneg (mK1_nonneg hρ.le hlh) hM0) ((norm_nonneg _).trans (hzw 0))
    refine opNorm_le_of_inner_le hC fun u v => ?_
    have c1 : ContinuousOn (fun ζ => κ ζ *
        inner ℂ v (liftCLM Ψ (fun a => ∏ l, (ζ l - w l a)⁻¹) u)) (mBdry lo hi ρ) :=
      hκc.mul (continuousOn_inner_lift' Ψ w hnew u v)
    have c2' := continuousOn_inner_lift' (ContinuousLinearEquiv.refl ℂ _)
      (fun l a => (z l a : ℂ)) hnez u v
    simp only [liftCLM_refl] at c2'
    have c2 : ContinuousOn (fun ζ => κ ζ *
        inner ℂ v (diagCLM (fun a => ∏ l, (ζ l - (z l a : ℂ))⁻¹) u)) (mBdry lo hi ρ) :=
      hκc.mul c2'
    rw [sub_apply, inner_sub_right, hrep u v, hrep2 u v, ← mul_sub, ← mInt_sub c1 c2, norm_mul,
      norm_two_pi_I_pow_inv]
    have hb := norm_mInt_le hρ.le hlh
      (G := fun ζ => κ ζ * inner ℂ v (liftCLM Ψ (fun a => ∏ l, (ζ l - w l a)⁻¹) u) -
        κ ζ * inner ℂ v (diagCLM (fun a => ∏ l, (ζ l - (z l a : ℂ))⁻¹) u))
      (B := M * (N * (2 / ρ) ^ (N - 1) * (2 * γ / ρ ^ 2) * ‖v‖ * ‖u‖)) (fun ζ hζ => by
        rw [← mul_sub, ← inner_sub_right, ← sub_apply, norm_mul]
        refine mul_le_mul (hM ζ hζ) ?_ (norm_nonneg _) hM0
        calc _ ≤ ‖v‖ * ‖(liftCLM Ψ (fun a => ∏ l, (ζ l - w l a)⁻¹) -
              diagCLM (fun a => ∏ l, (ζ l - (z l a : ℂ))⁻¹)) u‖ := norm_inner_le_norm _ _
          _ ≤ ‖v‖ * (‖liftCLM Ψ (fun a => ∏ l, (ζ l - w l a)⁻¹) -
              diagCLM (fun a => ∏ l, (ζ l - (z l a : ℂ))⁻¹)‖ * ‖u‖) := by
              gcongr; exact ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖v‖ * (N * (2 / ρ) ^ (N - 1) * (2 * γ / ρ ^ 2) * ‖u‖) := by
              gcongr; exact (hres ζ hζ).2
          _ = _ := by ring)
    calc _ ≤ ((2 * Real.pi) ^ N)⁻¹ * (M * (N * (2 / ρ) ^ (N - 1) * (2 * γ / ρ ^ 2) * ‖v‖ * ‖u‖) *
            ∏ l, ∑ k, (2 * (hi l k - lo l k) + 8 * ρ)) := by gcongr
      _ = ((2 * Real.pi) ^ N)⁻¹ * ((N * (2 / ρ) ^ (N - 1) * (2 / ρ ^ 2)) * M * γ * ‖v‖ * ‖u‖ *
            ∏ l, ∑ k, (2 * (hi l k - lo l k) + 8 * ρ)) := by ring
      _ = mK1 lo hi ρ * M * γ * ‖v‖ * ‖u‖ := by rw [hpow, mK1, hK0]; ring

/-- **FC.8′(iv)**: `‖κ(Z̃)‖ ≤ max_a |κ(z(a))| + mK₁ M γ`. -/
theorem mlifted_fun_bound_iv {lo hi : (l : Fin N) → Fin (m l) → ℝ} {ρ γ M : ℝ} (hρ : 0 < ρ)
    (hγ : γ ≤ ρ / 2) (hM0 : 0 ≤ M) (hlh : ∀ l k, lo l k ≤ hi l k) (hsep : Sep lo hi ρ)
    (z : Fin N → ι → ℝ) (w : Fin N → ι → ℂ) (hz : ∀ l a, ∃ k, z l a ∈ Icc (lo l k) (hi l k))
    (hzw : ∀ l, ‖liftCLM Ψ (w l) - diagCLM (fun a => (z l a : ℂ))‖ ≤ γ)
    {κ : (Fin N → ℂ) → ℂ} {U : Set (Fin N → ℂ)} (hU : IsOpen U) (hRU : mRect lo hi ρ ⊆ U)
    (hκ : DifferentiableOn ℂ κ U) (hM : ∀ ζ ∈ mBdry lo hi ρ, ‖κ ζ‖ ≤ M) {m₀ : ℝ}
    (hm₀ : 0 ≤ m₀) (hκz : ∀ a, ‖κ (fun l => (z l a : ℂ))‖ ≤ m₀) :
    ‖liftCLM Ψ (fun a => κ (fun l => w l a))‖ ≤ m₀ + mK1 lo hi ρ * M * γ := by
  have h2 := (mlifted_fun_bounds Ψ hρ hγ hM0 hlh hsep z w hz hzw hU hRU hκ hM).2
  have h1 : ‖diagCLM (fun a => κ (fun l => (z l a : ℂ)))‖ ≤ m₀ := norm_diagCLM_le hm₀ hκz
  calc ‖liftCLM Ψ (fun a => κ (fun l => w l a))‖
      = ‖diagCLM (fun a => κ (fun l => (z l a : ℂ))) + (liftCLM Ψ (fun a => κ (fun l => w l a)) -
          diagCLM (fun a => κ (fun l => (z l a : ℂ))))‖ := by rw [add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add h1 h2)

omit [Fintype ι] [DecidableEq ι] in
/-- **FC.9′**: an open set containing every product box of intervals contains all thin enough
unions of polyrectangles. -/
theorem exists_mRect_subset {lo hi : (l : Fin N) → Fin (m l) → ℝ}
    (hlh : ∀ l k, lo l k ≤ hi l k) {U : Set (Fin N → ℂ)} (hU : IsOpen U)
    (hbox : ∀ (k : (l : Fin N) → Fin (m l)) (x : Fin N → ℝ),
      (∀ l, x l ∈ Icc (lo l (k l)) (hi l (k l))) → (fun l => (x l : ℂ)) ∈ U) :
    ∃ ρU > 0, ρU ≤ 1 ∧ ∀ ρ, ρ ≤ ρU → mRect lo hi ρ ⊆ U := by
  have hk : ∀ k : (l : Fin N) → Fin (m l), ∃ ρk > 0, ρk ≤ 1 ∧ ∀ ρ, ρ ≤ ρk →
      polyRect (fun l => lo l (k l)) (fun l => hi l (k l)) ρ ⊆ U := fun k =>
    exists_polyRect_subset (fun l => hlh l (k l)) hU (hbox k)
  choose ρk hρk hρk1 hsub using hk
  rcases isEmpty_or_nonempty ((l : Fin N) → Fin (m l)) with he | hne
  · refine ⟨1, one_pos, le_rfl, fun ρ _ ζ hζ => ?_⟩
    obtain ⟨k, -⟩ := mem_iUnion.mp hζ
    exact (he.false k).elim
  · obtain ⟨k0, hk0⟩ := Finite.exists_min ρk
    refine ⟨ρk k0, hρk k0, hρk1 k0, fun ρ hρ ζ hζ => ?_⟩
    obtain ⟨k, hk⟩ := mem_iUnion.mp hζ
    exact hsub k ρ (hρ.trans (hk0 k)) hk

end CriticalCounting.Walks.Prop31.FC
