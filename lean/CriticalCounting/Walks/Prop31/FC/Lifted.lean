import CriticalCounting.Walks.Prop31.FC.Iter
import CriticalCounting.Walks.Prop31.FC.Ops

/-!
# FC/Lifted: lifted analytic functions — Cauchy representation and bounds (FC.8), contours (FC.9)

Lane L7 of the Prop 3.1 campaign. Blueprint B2 §4, FC.8–FC.9. Paper (`critical-counting-walks.tex`),
proof of Lemma 4.1, last paragraph:

> Integrate the joint resolvents on fixed contours inside the analytic domain. The diagonal
> resolvents are bounded, as are their perturbations by the Neumann series. Similarity gives a
> bounded operator `f̃_D`.

and §7, "Checking the perturbation bounds": "by the product Cauchy formula and Neumann series on
contours inside the tubes".

Setting (B2 FC.0): `E = EuclideanSpace ℂ ι`, a fixed similarity `Ψ : E ≃L[ℂ] E`, real inputs
`z l : ι → [lo_l, hi_l]` with diagonal operators `Z_l = diag z_l`, complex symbols `w l` with lifted
operators `Z̃_l = lift w_l` (pairwise commuting), `‖Z̃_l − Z_l‖ ≤ γ ≤ ρ/2`. For `κ` holomorphic near
the polyrectangle `∏_l Rect(lo_l, hi_l, ρ)`, `κ(Z̃) := lift (κ ∘ w)` and `κ(Z) := diag (κ ∘ z)`
(definitions, as in B2: no general holomorphic functional calculus is needed).

* `inner_liftCLM_eq_polyInt` (**FC.8(i)–(ii)**): `⟪v, κ(Z̃) u⟫ = (2πi)^{-N} ∮⋯∮ κ(ζ) ⟪v, ∏_l R̃_l(ζ_l) u⟫`,
  where `∏_l R̃_l(ζ_l) = lift (a ↦ ∏_l (ζ_l − w_l a)⁻¹)` (`liftCLM_prod_resolvents` identifies it with
  the product of the resolvents `R̃_l(ζ_l) = (ζ_l − Z̃_l)⁻¹`, in any order since they commute).
* `lifted_fun_bound_iv` (**FC.8(iv)**, review R-B2): `‖κ(Z̃)‖ ≤ max_a |κ(z(a))| + K₁ M γ`.
* `lifted_fun_bounds` (**FC.8(iii)**): `‖κ(Z̃)‖ ≤ K₀ M`, `‖κ(Z̃) − κ(Z)‖ ≤ K₁ M γ` with
  `K₀ = ∏_l |Γ_l| / (πρ)`, `|Γ_l| = 2 (hi_l − lo_l) + 8ρ`, `K₁ = (N/ρ) K₀`.
* `exists_polyRect_subset` (**FC.9**): an open `U ⊇ ∏_l [lo_l, hi_l]` contains
  `∏_l Rect(lo_l, hi_l, ρ)` for all `0 ≤ ρ ≤ ρ_U`, some `ρ_U > 0`.
* `lifted_fun_bounds_uniform`: FC.8 + FC.9 packaged with constants depending only on
  `(lo, hi, U, κ)`: there are `C, γ₀ > 0` with `‖κ(Z̃)‖ ≤ C`, `‖κ(Z̃) − κ(Z)‖ ≤ C γ` whenever
  `γ ≤ γ₀` (any `ι`, any `Ψ`).

## Deviations

* The hypothesis `|κ| ≤ M` is only required on the contour product (as in B2).
* Nothing else: B2's statement and constants are proved as written.
-/

noncomputable section

namespace CriticalCounting.Walks.Prop31.FC

open Complex Set CriticalCounting.Nonlinear ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

/-- `K₀ = ∏_l |Γ_l| / (πρ)`, `|Γ_l| = 2 (hi_l − lo_l) + 8ρ`. -/
def K0 (lo hi : Fin N → ℝ) (ρ : ℝ) : ℝ := ∏ l, (2 * (hi l - lo l) + 8 * ρ) / (Real.pi * ρ)

/-- `K₁ = (N/ρ) K₀`. -/
def K1 (lo hi : Fin N → ℝ) (ρ : ℝ) : ℝ := N / ρ * K0 lo hi ρ

lemma K0_nonneg {lo hi : Fin N → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hlh : ∀ l, lo l ≤ hi l) :
    0 ≤ K0 lo hi ρ :=
  Finset.prod_nonneg fun l _ => div_nonneg (by linarith [hlh l]) (by positivity)

lemma K1_nonneg {lo hi : Fin N → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hlh : ∀ l, lo l ≤ hi l) :
    0 ≤ K1 lo hi ρ :=
  mul_nonneg (div_nonneg (Nat.cast_nonneg _) hρ) (K0_nonneg hρ hlh)

lemma norm_two_pi_I_pow_inv : ‖((2 * Real.pi * I) ^ N)⁻¹‖ = ((2 * Real.pi) ^ N)⁻¹ := by
  rw [norm_inv, norm_pow, norm_mul, norm_I, mul_one, norm_mul, Complex.norm_real,
    Complex.norm_ofNat, Real.norm_of_nonneg Real.pi_pos.le]

lemma corner_mem_polyBdry (lo hi : Fin N → ℝ) (ρ : ℝ) :
    (fun l => cLo (lo l) ρ) ∈ polyBdry lo hi ρ :=
  fun _ _ => Or.inl ⟨Set.left_mem_uIcc, Or.inl rfl⟩

/-! ### FC.8(i): the Cauchy representation -/

lemma continuousOn_prod_inv {lo hi : Fin N → ℝ} {ρ : ℝ} {y : Fin N → ℂ}
    (hy : ∀ l, InOpenRect (cLo (lo l) ρ) (cHi (hi l) ρ) (y l)) :
    ContinuousOn (fun ζ : Fin N → ℂ => ∏ l, (ζ l - y l)⁻¹) (polyBdry lo hi ρ) := by
  refine continuousOn_finsetProd _ fun l _ => ?_
  refine ((continuous_apply l).continuousOn.sub continuousOn_const).inv₀ fun ζ hζ => ?_
  obtain ⟨h1, h2, h3, h4⟩ := hy l
  exact sub_ne_zero.mpr (ne_of_mem_rectBdry h1 h2 h3 h4 (hζ l (mem_univ l)))

variable (Ψ : EuclideanSpace ℂ ι ≃L[ℂ] EuclideanSpace ℂ ι)

/-- The product of the lifted resolvents is the lift of the product of the pointwise inverses. -/
lemma liftCLM_prod_resolvents (w : Fin N → ι → ℂ) (ζ : Fin N → ℂ) :
    liftCLM Ψ (fun a => ∏ l, (ζ l - w l a)⁻¹) =
      (List.ofFn fun l => liftCLM Ψ (fun a => (ζ l - w l a)⁻¹)).prod := by
  induction N with
  | zero => simp [liftCLM_one]
  | succ N ih =>
    rw [liftCLM_prod_succ, List.ofFn_succ, List.prod_cons, ih (fun l => w l.succ)
      (fun l => ζ l.succ)]

lemma continuousOn_inner_lift {lo hi : Fin N → ℝ} {ρ : ℝ} (w : Fin N → ι → ℂ)
    (hw : ∀ l a, InOpenRect (cLo (lo l) ρ) (cHi (hi l) ρ) (w l a))
    (u v : EuclideanSpace ℂ ι) :
    ContinuousOn (fun ζ : Fin N → ℂ =>
      inner ℂ v (liftCLM Ψ (fun a => ∏ l, (ζ l - w l a)⁻¹) u)) (polyBdry lo hi ρ) := by
  simp_rw [inner_liftCLM]
  exact continuousOn_finsetSum _ fun a _ =>
    continuousOn_const.mul ((continuousOn_prod_inv (fun l => hw l a)).mul continuousOn_const)

/-- **FC.8(i)** (Cauchy representation): for `κ` holomorphic on an open `U ⊇ ∏_l Rect_l` and
symbols `w l a` in the open rectangles,
`⟪v, lift (κ ∘ w) u⟫ = (2πi)^{-N} ∮⋯∮ κ(ζ) ⟪v, lift (a ↦ ∏_l (ζ_l − w_l a)⁻¹) u⟫ dζ`.
(With `Ψ = 1` and `w = z` this is FC.8(ii) for `diag (κ ∘ z)`.) -/
theorem inner_liftCLM_eq_polyInt {lo hi : Fin N → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hlh : ∀ l, lo l ≤ hi l) {κ : (Fin N → ℂ) → ℂ} {U : Set (Fin N → ℂ)} (hU : IsOpen U)
    (hRU : polyRect lo hi ρ ⊆ U) (hκ : DifferentiableOn ℂ κ U) (w : Fin N → ι → ℂ)
    (hw : ∀ l a, InOpenRect (cLo (lo l) ρ) (cHi (hi l) ρ) (w l a)) (u v : EuclideanSpace ℂ ι) :
    inner ℂ v (liftCLM Ψ (fun a => κ (fun l => w l a)) u) =
      ((2 * Real.pi * I) ^ N)⁻¹ * polyInt lo hi ρ
        (fun ζ => κ ζ * inner ℂ v (liftCLM Ψ (fun a => ∏ l, (ζ l - w l a)⁻¹) u)) := by
  set c : ι → ℂ := fun a =>
    conj ((ContinuousLinearMap.adjoint (Ψ : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) v) a) *
      (Ψ.symm u) a with hc
  have hpt : ∀ a, κ (fun l => w l a) = ((2 * Real.pi * I) ^ N)⁻¹ *
      polyInt lo hi ρ (fun ζ => κ ζ * ∏ l, (ζ l - w l a)⁻¹) := by
    intro a
    rw [polyInt_cauchy hρ hlh hU hRU hκ (y := fun l => w l a) (fun l => hw l a), ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ (by simp [Real.pi_ne_zero])), one_mul]
  have hκc : ContinuousOn κ (polyBdry lo hi ρ) :=
    hκ.continuousOn.mono ((polyBdry_subset_polyRect hρ hlh).trans hRU)
  have hfun : (fun ζ => κ ζ * inner ℂ v (liftCLM Ψ (fun a => ∏ l, (ζ l - w l a)⁻¹) u)) =
      fun ζ => ∑ a, c a * (κ ζ * ∏ l, (ζ l - w l a)⁻¹) := by
    funext ζ
    rw [inner_liftCLM, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by simp only [hc]; ring
  have hs : iterRectV N (fun l => cLo (lo l) ρ) (fun l => cHi (hi l) ρ)
      (fun ζ => ∑ a, c a * (κ ζ * ∏ l, (ζ l - w l a)⁻¹)) =
      ∑ a, iterRectV N (fun l => cLo (lo l) ρ) (fun l => cHi (hi l) ρ)
        (fun ζ => c a * (κ ζ * ∏ l, (ζ l - w l a)⁻¹)) :=
    iterRectV_sum _ (fun a ζ => c a * (κ ζ * ∏ l, (ζ l - w l a)⁻¹)) fun a _ =>
      continuousOn_const.mul (hκc.mul (continuousOn_prod_inv (fun l => hw l a)))
  rw [hfun, polyInt, hs]
  simp_rw [iterRectV_const_mul, inner_liftCLM, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hpt a, polyInt]
  simp only [hc]
  ring

/-! ### FC.8(iii): the bounds -/

/-- **FC.8(iii)** (lifted analytic functions are bounded and close to the diagonal ones).
Setting FC.0: `z l a ∈ [lo_l, hi_l]` real, `‖lift w_l − diag z_l‖ ≤ γ ≤ ρ/2`, `κ` holomorphic on
an open `U ⊇ ∏_l Rect(lo_l, hi_l, ρ)` with `|κ| ≤ M` on the contours. Then
`‖κ(Z̃)‖ ≤ K₀ M` and `‖κ(Z̃) − κ(Z)‖ ≤ K₁ M γ`. -/
theorem lifted_fun_bounds {lo hi : Fin N → ℝ} {ρ γ M : ℝ} (hρ : 0 < ρ) (hγ : γ ≤ ρ / 2)
    (hlh : ∀ l, lo l ≤ hi l) (z : Fin N → ι → ℝ) (w : Fin N → ι → ℂ)
    (hz : ∀ l a, z l a ∈ Set.Icc (lo l) (hi l))
    (hzw : ∀ l, ‖liftCLM Ψ (w l) - diagCLM (fun a => (z l a : ℂ))‖ ≤ γ)
    {κ : (Fin N → ℂ) → ℂ} {U : Set (Fin N → ℂ)} (hU : IsOpen U) (hRU : polyRect lo hi ρ ⊆ U)
    (hκ : DifferentiableOn ℂ κ U) (hM : ∀ ζ ∈ polyBdry lo hi ρ, ‖κ ζ‖ ≤ M) :
    ‖liftCLM Ψ (fun a => κ (fun l => w l a))‖ ≤ K0 lo hi ρ * M ∧
      ‖liftCLM Ψ (fun a => κ (fun l => w l a)) - diagCLM (fun a => κ (fun l => (z l a : ℂ)))‖
        ≤ K1 lo hi ρ * M * γ := by
  have hγρ : γ < ρ := by linarith
  have hw : ∀ l a, InOpenRect (cLo (lo l) ρ) (cHi (hi l) ρ) (w l a) := by
    intro l a
    obtain ⟨b, hb⟩ := exists_near_of_lift Ψ _ _ (hzw l) a
    exact inOpenRect_of_near hγρ (hz l b) hb
  have hzo : ∀ l a, InOpenRect (cLo (lo l) ρ) (cHi (hi l) ρ) ((z l a : ℂ)) := fun l a =>
    inOpenRect_of_near (γ := 0) hρ (hz l a) (by simp)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ (corner_mem_polyBdry lo hi ρ))
  have hκc : ContinuousOn κ (polyBdry lo hi ρ) :=
    hκ.continuousOn.mono ((polyBdry_subset_polyRect hρ.le hlh).trans hRU)
  -- resolvent bounds on the contour product
  have hres : ∀ ζ ∈ polyBdry lo hi ρ,
      ‖liftCLM Ψ (fun a => ∏ l, (ζ l - w l a)⁻¹)‖ ≤ (2 / ρ) ^ N ∧
      ‖liftCLM Ψ (fun a => ∏ l, (ζ l - w l a)⁻¹) - diagCLM (fun a => ∏ l, (ζ l - (z l a : ℂ))⁻¹)‖
        ≤ N * (2 / ρ) ^ (N - 1) * (2 * γ / ρ ^ 2) := by
    intro ζ hζ
    have hd : ∀ l b, ρ ≤ ‖ζ l - (z l b : ℂ)‖ := fun l b =>
      le_norm_sub_of_mem_bdry hρ.le (hζ l (mem_univ l)) (hz l b)
    have hR := fun l => resolvent_bounds Ψ (fun a => (z l a : ℂ)) (w l) hρ hγ (hzw l) (hd l)
    exact prod_lift_bounds Ψ N (fun l a => (ζ l - w l a)⁻¹) (fun l a => (ζ l - (z l a : ℂ))⁻¹)
      (by positivity) (fun l => (hR l).2.1)
      (fun l => (hR l).2.2.1.trans (div_le_div_of_nonneg_right (by norm_num) hρ.le))
      (fun l => (hR l).2.2.2)
  have hK0 : K0 lo hi ρ = ((2 * Real.pi) ^ N)⁻¹ * (2 / ρ) ^ N *
      ∏ l, (2 * (hi l - lo l) + 8 * ρ) := by
    have hπ := Real.pi_pos
    have hρ0 : ρ ≠ 0 := hρ.ne'
    rw [show ((2 * Real.pi) ^ N)⁻¹ * (2 / ρ) ^ N * ∏ l, (2 * (hi l - lo l) + 8 * ρ) =
        ∏ l, ((2 * Real.pi)⁻¹ * (2 / ρ) * (2 * (hi l - lo l) + 8 * ρ)) by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, inv_pow]]
    unfold K0
    refine Finset.prod_congr rfl fun l _ => ?_
    field_simp
  have hpow : (N : ℝ) * (2 / ρ) ^ (N - 1) * (2 / ρ ^ 2) = N / ρ * (2 / ρ) ^ N := by
    have hρ0 : ρ ≠ 0 := hρ.ne'
    rcases N with _ | N
    · simp
    · simp only [Nat.add_sub_cancel]; rw [pow_succ]; ring
  constructor
  · refine opNorm_le_of_inner_le (mul_nonneg (K0_nonneg hρ.le hlh) hM0) fun u v => ?_
    rw [inner_liftCLM_eq_polyInt Ψ hρ.le hlh hU hRU hκ w hw u v, norm_mul, norm_two_pi_I_pow_inv]
    have hb := norm_polyInt_le hρ.le hlh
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
    calc ((2 * Real.pi) ^ N)⁻¹ * ‖polyInt lo hi ρ (fun ζ => κ ζ *
          inner ℂ v (liftCLM Ψ (fun a => ∏ l, (ζ l - w l a)⁻¹) u))‖
        ≤ ((2 * Real.pi) ^ N)⁻¹ * (M * ((2 / ρ) ^ N * ‖v‖ * ‖u‖) *
            ∏ l, (2 * (hi l - lo l) + 8 * ρ)) := by gcongr
      _ = K0 lo hi ρ * M * ‖v‖ * ‖u‖ := by rw [hK0]; ring
  · have hC : 0 ≤ K1 lo hi ρ * M * γ := by
      rcases N with _ | N
      · simp [K1]
      · exact mul_nonneg (mul_nonneg (K1_nonneg hρ.le hlh) hM0) ((norm_nonneg _).trans (hzw 0))
    refine opNorm_le_of_inner_le hC fun u v => ?_
    have e2 := inner_liftCLM_eq_polyInt (ContinuousLinearEquiv.refl ℂ _) hρ.le hlh hU hRU hκ
      (fun l a => (z l a : ℂ)) hzo u v
    simp only [liftCLM_refl] at e2
    have c1 : ContinuousOn (fun ζ => κ ζ *
        inner ℂ v (liftCLM Ψ (fun a => ∏ l, (ζ l - w l a)⁻¹) u)) (polyBdry lo hi ρ) :=
      hκc.mul (continuousOn_inner_lift Ψ w hw u v)
    have c2' := continuousOn_inner_lift (ContinuousLinearEquiv.refl ℂ _)
      (fun l a => (z l a : ℂ)) hzo u v
    simp only [liftCLM_refl] at c2'
    have c2 : ContinuousOn (fun ζ => κ ζ *
        inner ℂ v (diagCLM (fun a => ∏ l, (ζ l - (z l a : ℂ))⁻¹) u)) (polyBdry lo hi ρ) :=
      hκc.mul c2'
    rw [sub_apply, inner_sub_right,
      inner_liftCLM_eq_polyInt Ψ hρ.le hlh hU hRU hκ w hw u v, e2, ← mul_sub, polyInt, polyInt,
      ← iterRectV_sub c1 c2, norm_mul, norm_two_pi_I_pow_inv]
    have hb := norm_iterRectV_le (z := fun l => cLo (lo l) ρ) (w := fun l => cHi (hi l) ρ)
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
    simp only [rectPerim_corners hρ.le (hlh _)] at hb
    calc ((2 * Real.pi) ^ N)⁻¹ * ‖iterRectV N (fun l => cLo (lo l) ρ) (fun l => cHi (hi l) ρ)
          (fun ζ => κ ζ * inner ℂ v (liftCLM Ψ (fun a => ∏ l, (ζ l - w l a)⁻¹) u) -
            κ ζ * inner ℂ v (diagCLM (fun a => ∏ l, (ζ l - (z l a : ℂ))⁻¹) u))‖
        ≤ ((2 * Real.pi) ^ N)⁻¹ * (M * (N * (2 / ρ) ^ (N - 1) * (2 * γ / ρ ^ 2) * ‖v‖ * ‖u‖) *
            ∏ l, (2 * (hi l - lo l) + 8 * ρ)) := by gcongr
      _ = ((2 * Real.pi) ^ N)⁻¹ * ((N * (2 / ρ) ^ (N - 1) * (2 / ρ ^ 2)) * M * γ * ‖v‖ * ‖u‖ *
            ∏ l, (2 * (hi l - lo l) + 8 * ρ)) := by ring
      _ = K1 lo hi ρ * M * γ * ‖v‖ * ‖u‖ := by rw [hpow, K1, hK0]; ring

/-- **FC.8(iv)** (review R-B2, MINOR 1): a norm bound that does not deteriorate as the tube
narrows: `‖κ(Z̃)‖ ≤ max_a |κ(z(a))| + K₁ M γ`. -/
theorem lifted_fun_bound_iv {lo hi : Fin N → ℝ} {ρ γ M : ℝ} (hρ : 0 < ρ) (hγ : γ ≤ ρ / 2)
    (hlh : ∀ l, lo l ≤ hi l) (z : Fin N → ι → ℝ) (w : Fin N → ι → ℂ)
    (hz : ∀ l a, z l a ∈ Set.Icc (lo l) (hi l))
    (hzw : ∀ l, ‖liftCLM Ψ (w l) - diagCLM (fun a => (z l a : ℂ))‖ ≤ γ)
    {κ : (Fin N → ℂ) → ℂ} {U : Set (Fin N → ℂ)} (hU : IsOpen U) (hRU : polyRect lo hi ρ ⊆ U)
    (hκ : DifferentiableOn ℂ κ U) (hM : ∀ ζ ∈ polyBdry lo hi ρ, ‖κ ζ‖ ≤ M) {m₀ : ℝ}
    (hm₀ : 0 ≤ m₀) (hκz : ∀ a, ‖κ (fun l => (z l a : ℂ))‖ ≤ m₀) :
    ‖liftCLM Ψ (fun a => κ (fun l => w l a))‖ ≤ m₀ + K1 lo hi ρ * M * γ := by
  have h2 := (lifted_fun_bounds Ψ hρ hγ hlh z w hz hzw hU hRU hκ hM).2
  have h1 : ‖diagCLM (fun a => κ (fun l => (z l a : ℂ)))‖ ≤ m₀ := norm_diagCLM_le hm₀ hκz
  calc ‖liftCLM Ψ (fun a => κ (fun l => w l a))‖
      = ‖diagCLM (fun a => κ (fun l => (z l a : ℂ))) + (liftCLM Ψ (fun a => κ (fun l => w l a)) -
          diagCLM (fun a => κ (fun l => (z l a : ℂ))))‖ := by rw [add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add h1 h2)

end CriticalCounting.Walks.Prop31.FC
