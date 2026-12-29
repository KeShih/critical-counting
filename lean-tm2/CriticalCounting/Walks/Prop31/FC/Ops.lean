import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# FC/Ops: diagonal multipliers, lifts by a common similarity, resolvent bounds

Lane L7 of the Prop 3.1 campaign. Blueprint B2 §4, FC.0–FC.3. Paper (`critical-counting-walks.tex`),
proof of Lemma 4.1: "The diagonal resolvents are bounded, as are their perturbations by the Neumann
series. Similarity gives a bounded operator `f̃_D`."

Setting FC.0: `E = EuclideanSpace ℂ ι` (`ι` finite) with its standard orthonormal basis;
`diagCLM g` is multiplication by `g : ι → ℂ` in that basis; for a fixed `Ψ : E ≃L[ℂ] E`,
`liftCLM Ψ g = Ψ ∘ diagCLM g ∘ Ψ⁻¹`. `g ↦ liftCLM Ψ g` is a unital algebra homomorphism
(`liftCLM_mul`, `liftCLM_const`, ...), so all lifts by one `Ψ` commute.

* `diagCLM_apply`, `norm_diagCLM_le`, `le_norm_diagCLM_apply` (**FC.1** in the form
  "`|g| ≥ ρ` pointwise ⇒ `‖diag g u‖ ≥ ρ ‖u‖`"), `adjoint_diagCLM`.
* `inner_liftCLM`: `⟪v, lift g u⟫ = Σ_a conj((Ψ† v)_a) g(a) (Ψ⁻¹ u)_a`.
* `opNorm_le_of_inner_le`: operator norm from the bilinear bound.
* `exists_near_of_lift` (**FC.3**, Bauer–Fike for the normal `diag z`): if
  `‖lift w − diag z‖ ≤ γ` then every `w a` is within `γ` of some `z b`.
* `resolvent_bounds` (**FC.1–FC.2**): if `|ζ − z b| ≥ ρ` for all `b` and `γ ≤ ρ/2`, then
  `ζ ≠ w a`, `‖lift (ζ − w)⁻¹‖ ≤ 2/ρ`, `‖diag (ζ − z)⁻¹‖ ≤ 1/ρ` and
  `‖lift (ζ − w)⁻¹ − diag (ζ − z)⁻¹‖ ≤ 2γ/ρ²`. The resolvents are *defined* as lifts of the
  pointwise inverses; `lift (ζ − w) ∘ lift (ζ − w)⁻¹ = 1` is the homomorphism property.
* `prod_lift_bounds`: telescoping for products of `N` lifted factors.

## Deviations

* The resolvent `(ζ − Z̃)⁻¹` is represented by `liftCLM Ψ (fun a => (ζ − w a)⁻¹)` (it is the
  two-sided inverse of `ζ − liftCLM Ψ w`, `mul_liftCLM_inv`); no Neumann series is needed: the
  lower bound `‖(ζ − Z̃) x‖ ≥ (ρ − γ)‖x‖` gives the same estimate (B2 FC.2 "lower-bound route").
-/

noncomputable section

namespace CriticalCounting.Walks.Prop31.FC

open Complex ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "E" => EuclideanSpace ℂ ι

/-! ### Diagonal multipliers -/

/-- Multiplication by `g` in the standard orthonormal basis of `EuclideanSpace ℂ ι`. -/
def diagCLM (g : ι → ℂ) : E →L[ℂ] E :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal g)

@[simp] lemma diagCLM_apply (g : ι → ℂ) (u : E) (i : ι) : diagCLM g u i = g i * u i := by
  simp [diagCLM, Matrix.mulVec_diagonal]

lemma diagCLM_mul (f g : ι → ℂ) : diagCLM (fun i => f i * g i) = diagCLM f * diagCLM g := by
  ext u i; simp [mul_assoc]

lemma diagCLM_const (c : ℂ) : diagCLM (fun _ : ι => c) = c • (1 : E →L[ℂ] E) := by
  ext u i; simp

lemma diagCLM_one : diagCLM (fun _ : ι => (1 : ℂ)) = (1 : E →L[ℂ] E) := by
  ext u i; simp

lemma diagCLM_add (f g : ι → ℂ) : diagCLM (fun i => f i + g i) = diagCLM f + diagCLM g := by
  ext u i; simp [add_mul]

lemma diagCLM_sub (f g : ι → ℂ) : diagCLM (fun i => f i - g i) = diagCLM f - diagCLM g := by
  ext u i; simp [sub_mul]

lemma diagCLM_smul (c : ℂ) (f : ι → ℂ) : diagCLM (fun i => c * f i) = c • diagCLM f := by
  ext u i; simp [mul_assoc]

lemma diagCLM_sum {κ : Type*} (s : Finset κ) (f : κ → ι → ℂ) :
    diagCLM (fun i => ∑ k ∈ s, f k i) = ∑ k ∈ s, diagCLM (f k) := by
  ext u i; simp [Finset.sum_mul]

lemma adjoint_diagCLM (g : ι → ℂ) :
    ContinuousLinearMap.adjoint (diagCLM g) = diagCLM (fun i => conj (g i)) := by
  rw [← ContinuousLinearMap.star_eq_adjoint, diagCLM, ← map_star, Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose]
  rfl

lemma norm_diagCLM_apply_sq (g : ι → ℂ) (u : E) :
    ‖diagCLM g u‖ ^ 2 = ∑ i, ‖g i‖ ^ 2 * ‖u i‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [mul_pow]

/-- Comparison of diagonal multipliers: `|g| ≤ c |h|` pointwise ⇒ `‖g u‖ ≤ c ‖h u‖`. -/
lemma norm_diagCLM_apply_le_of_le {g h : ι → ℂ} {c : ℝ} (hc : 0 ≤ c)
    (hgh : ∀ i, ‖g i‖ ≤ c * ‖h i‖) (u : E) : ‖diagCLM g u‖ ≤ c * ‖diagCLM h u‖ := by
  have hsq : ‖diagCLM g u‖ ^ 2 ≤ (c * ‖diagCLM h u‖) ^ 2 := by
    rw [mul_pow, norm_diagCLM_apply_sq, norm_diagCLM_apply_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : ‖g i‖ ^ 2 ≤ c ^ 2 * ‖h i‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hgh i) 2
    calc ‖g i‖ ^ 2 * ‖u i‖ ^ 2 ≤ (c ^ 2 * ‖h i‖ ^ 2) * ‖u i‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = c ^ 2 * (‖h i‖ ^ 2 * ‖u i‖ ^ 2) := by ring
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

lemma norm_diagCLM_apply_le {g : ι → ℂ} {C : ℝ} (hC : 0 ≤ C) (hg : ∀ i, ‖g i‖ ≤ C) (u : E) :
    ‖diagCLM g u‖ ≤ C * ‖u‖ := by
  have := norm_diagCLM_apply_le_of_le (h := fun _ => 1) hC (fun i => by simpa using hg i) u
  rw [diagCLM_one] at this
  simpa using this

lemma norm_diagCLM_le {g : ι → ℂ} {C : ℝ} (hC : 0 ≤ C) (hg : ∀ i, ‖g i‖ ≤ C) :
    ‖diagCLM g‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC (norm_diagCLM_apply_le hC hg)

/-- **FC.1** (lower bound): `|g| ≥ ρ ≥ 0` pointwise ⇒ `‖diag g u‖ ≥ ρ ‖u‖`. -/
lemma le_norm_diagCLM_apply {g : ι → ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hg : ∀ i, ρ ≤ ‖g i‖) (u : E) :
    ρ * ‖u‖ ≤ ‖diagCLM g u‖ := by
  have := norm_diagCLM_apply_le_of_le (g := fun _ => (ρ : ℂ)) (h := g) (c := 1) zero_le_one
    (fun i => by simpa [abs_of_nonneg hρ] using hg i) u
  rw [diagCLM_const] at this
  simpa [norm_smul, abs_of_nonneg hρ] using this

/-! ### Lifts by a common similarity -/

/-- The lift `Ψ ∘ diag g ∘ Ψ⁻¹` of the diagonal multiplier `g`. -/
def liftCLM (Ψ : E ≃L[ℂ] E) (g : ι → ℂ) : E →L[ℂ] E :=
  (Ψ : E →L[ℂ] E) ∘L diagCLM g ∘L (Ψ.symm : E →L[ℂ] E)

variable (Ψ : EuclideanSpace ℂ ι ≃L[ℂ] EuclideanSpace ℂ ι)

lemma liftCLM_apply (g : ι → ℂ) (u : E) : liftCLM Ψ g u = Ψ (diagCLM g (Ψ.symm u)) := rfl

lemma liftCLM_refl (g : ι → ℂ) : liftCLM (ContinuousLinearEquiv.refl ℂ E) g = diagCLM g := by
  ext u i; rfl

lemma liftCLM_mul (f g : ι → ℂ) :
    liftCLM Ψ (fun i => f i * g i) = liftCLM Ψ f * liftCLM Ψ g := by
  ext1 u
  simp only [liftCLM_apply, mul_apply_eq_comp, ContinuousLinearEquiv.symm_apply_apply,
    diagCLM_mul]

lemma liftCLM_const (c : ℂ) : liftCLM Ψ (fun _ => c) = c • (1 : E →L[ℂ] E) := by
  ext1 u
  simp [liftCLM_apply, diagCLM_const]

lemma liftCLM_one : liftCLM Ψ (fun _ => (1 : ℂ)) = (1 : E →L[ℂ] E) := by
  rw [liftCLM_const, one_smul]

lemma liftCLM_add (f g : ι → ℂ) :
    liftCLM Ψ (fun i => f i + g i) = liftCLM Ψ f + liftCLM Ψ g := by
  ext1 u; simp [liftCLM_apply, diagCLM_add]

lemma liftCLM_sub (f g : ι → ℂ) :
    liftCLM Ψ (fun i => f i - g i) = liftCLM Ψ f - liftCLM Ψ g := by
  ext1 u; simp [liftCLM_apply, diagCLM_sub]

lemma liftCLM_smul (c : ℂ) (f : ι → ℂ) : liftCLM Ψ (fun i => c * f i) = c • liftCLM Ψ f := by
  ext1 u; simp [liftCLM_apply, diagCLM_smul]

lemma liftCLM_sum {κ : Type*} (s : Finset κ) (f : κ → ι → ℂ) :
    liftCLM Ψ (fun i => ∑ k ∈ s, f k i) = ∑ k ∈ s, liftCLM Ψ (f k) := by
  ext1 u; simp [liftCLM_apply, diagCLM_sum, map_sum]

lemma liftCLM_comm (f g : ι → ℂ) : liftCLM Ψ f * liftCLM Ψ g = liftCLM Ψ g * liftCLM Ψ f := by
  rw [← liftCLM_mul, ← liftCLM_mul]; simp_rw [mul_comm]

/-- `liftCLM Ψ` is linear in the symbol (bundled), so it commutes with integrals. -/
def liftLM : (ι → ℂ) →ₗ[ℂ] (E →L[ℂ] E) where
  toFun := liftCLM Ψ
  map_add' f g := liftCLM_add Ψ f g
  map_smul' c f := liftCLM_smul Ψ c f

lemma inner_liftCLM (g : ι → ℂ) (u v : E) :
    inner ℂ v (liftCLM Ψ g u) =
      ∑ a, conj ((ContinuousLinearMap.adjoint (Ψ : E →L[ℂ] E) v) a) *
        (g a * (Ψ.symm u) a) := by
  rw [liftCLM_apply, show Ψ (diagCLM g (Ψ.symm u)) =
    (Ψ : E →L[ℂ] E) (diagCLM g (Ψ.symm u)) from rfl,
    ← ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply]
  simp only [diagCLM_apply, RCLike.inner_apply']

/-! ### Operator norms from bilinear bounds -/

omit [DecidableEq ι] in
lemma opNorm_le_of_inner_le {T : E →L[ℂ] E} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ u v : E, ‖inner ℂ v (T u)‖ ≤ C * ‖v‖ * ‖u‖) : ‖T‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun u => ?_
  have h1 := h u (T u)
  have h2 : ‖T u‖ ^ 2 ≤ ‖inner ℂ (T u) (T u)‖ := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]; exact RCLike.re_le_norm _
  rcases (norm_nonneg (T u)).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · nlinarith

/-! ### FC.3: location of the eigenvalues of the lifts -/

lemma liftCLM_apply_single (w : ι → ℂ) (a : ι) :
    liftCLM Ψ w (Ψ (EuclideanSpace.single a 1)) = w a • Ψ (EuclideanSpace.single a 1) := by
  rw [liftCLM_apply, ContinuousLinearEquiv.symm_apply_apply, ← map_smul]
  congr 1
  ext i
  by_cases h : i = a
  · subst h; simp
  · simp [h]

/-- **FC.3** (Bauer–Fike for the normal operator `diag z`): if `‖lift w − diag z‖ ≤ γ`, every
eigenvalue `w a` of the lift is within `γ` of some `z b`. -/
lemma exists_near_of_lift (z w : ι → ℂ) {γ : ℝ}
    (h : ‖liftCLM Ψ w - diagCLM z‖ ≤ γ) (a : ι) : ∃ b, ‖w a - z b‖ ≤ γ := by
  by_contra hcon
  push Not at hcon
  set x : E := Ψ (EuclideanSpace.single a 1) with hx
  have hx0 : x ≠ 0 := by
    rw [hx, Ne, ContinuousLinearEquiv.map_eq_zero_iff]
    simp
  set m := Finset.univ.inf' ⟨a, Finset.mem_univ a⟩ (fun b => ‖w a - z b‖) with hm
  have hγm : γ < m := (Finset.lt_inf'_iff _).mpr fun b _ => hcon b
  have hm0 : 0 ≤ m := Finset.le_inf' _ _ fun b _ => norm_nonneg _
  have hlow : m * ‖x‖ ≤ ‖diagCLM (fun b => w a - z b) x‖ :=
    le_norm_diagCLM_apply hm0 (fun b => Finset.inf'_le _ (Finset.mem_univ b)) x
  have heq : diagCLM (fun b => w a - z b) x = (liftCLM Ψ w - diagCLM z) x := by
    rw [diagCLM_sub, diagCLM_const, sub_apply,
      sub_apply, hx, liftCLM_apply_single]
    simp
  have hup : ‖(liftCLM Ψ w - diagCLM z) x‖ ≤ γ * ‖x‖ :=
    ((liftCLM Ψ w - diagCLM z).le_opNorm x).trans (by gcongr)
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  rw [heq] at hlow
  nlinarith

/-! ### FC.1–FC.2: resolvent bounds -/

lemma mul_liftCLM_inv (w : ι → ℂ) (hw : ∀ a, w a ≠ 0) :
    liftCLM Ψ w * liftCLM Ψ (fun a => (w a)⁻¹) = 1 := by
  rw [← liftCLM_mul]
  simp_rw [mul_inv_cancel₀ (hw _)]
  exact liftCLM_one Ψ

lemma liftCLM_inv_mul (w : ι → ℂ) (hw : ∀ a, w a ≠ 0) :
    liftCLM Ψ (fun a => (w a)⁻¹) * liftCLM Ψ w = 1 := by
  rw [← liftCLM_mul]
  simp_rw [inv_mul_cancel₀ (hw _)]
  exact liftCLM_one Ψ

/-- **FC.1–FC.2** (resolvent bounds). If `‖lift w − diag z‖ ≤ γ ≤ ρ/2` and `|ζ − z b| ≥ ρ > 0`
for all `b`, then `ζ ≠ w a` for all `a`, the lifted resolvent has norm `≤ 2/ρ`, the diagonal
resolvent has norm `≤ 1/ρ`, and they differ by at most `2γ/ρ²` in norm. -/
theorem resolvent_bounds (z w : ι → ℂ) {ρ γ : ℝ} (hρ : 0 < ρ) (hγ : γ ≤ ρ / 2)
    (h : ‖liftCLM Ψ w - diagCLM z‖ ≤ γ) {ζ : ℂ} (hζ : ∀ b, ρ ≤ ‖ζ - z b‖) :
    (∀ a, ζ - w a ≠ 0) ∧ ‖liftCLM Ψ (fun a => (ζ - w a)⁻¹)‖ ≤ 2 / ρ ∧
      ‖diagCLM (fun a => (ζ - z a)⁻¹)‖ ≤ 1 / ρ ∧
      ‖liftCLM Ψ (fun a => (ζ - w a)⁻¹) - diagCLM (fun a => (ζ - z a)⁻¹)‖ ≤ 2 * γ / ρ ^ 2 := by
  have hγ0 : 0 ≤ γ := (norm_nonneg _).trans h
  -- the eigenvalues `w a` stay away from `ζ`
  have hne : ∀ a, ζ - w a ≠ 0 := by
    intro a
    obtain ⟨b, hb⟩ := exists_near_of_lift Ψ z w h a
    have : ‖ζ - z b‖ ≤ ‖ζ - w a‖ + ‖w a - z b‖ := by
      calc ‖ζ - z b‖ = ‖(ζ - w a) + (w a - z b)‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    intro h0
    rw [h0, norm_zero] at this
    linarith [hζ b]
  have hnez : ∀ a, ζ - z a ≠ 0 := fun a h0 => by
    have := hζ a; rw [h0, norm_zero] at this; linarith
  set Rt := liftCLM Ψ (fun a => (ζ - w a)⁻¹) with hRt
  set R := diagCLM (fun a => (ζ - z a)⁻¹) with hR
  -- `ζ − Z̃` and `ζ − Z`
  have hdiff : liftCLM Ψ (fun a => ζ - w a) - diagCLM (fun a => ζ - z a) =
      -(liftCLM Ψ w - diagCLM z) := by
    rw [liftCLM_sub, diagCLM_sub, liftCLM_const, diagCLM_const]; abel
  -- the lower bound `‖(ζ − Z̃) x‖ ≥ (ρ/2) ‖x‖`
  have hlow : ∀ x : E, ρ / 2 * ‖x‖ ≤ ‖liftCLM Ψ (fun a => ζ - w a) x‖ := by
    intro x
    have h1 : ρ * ‖x‖ ≤ ‖diagCLM (fun a => ζ - z a) x‖ := le_norm_diagCLM_apply hρ.le hζ x
    have h2 : ‖(liftCLM Ψ w - diagCLM z) x‖ ≤ γ * ‖x‖ :=
      ((liftCLM Ψ w - diagCLM z).le_opNorm x).trans (by gcongr)
    have h3 : liftCLM Ψ (fun a => ζ - w a) x =
        diagCLM (fun a => ζ - z a) x - (liftCLM Ψ w - diagCLM z) x := by
      have e : liftCLM Ψ (fun a => ζ - w a) =
          diagCLM (fun a => ζ - z a) - (liftCLM Ψ w - diagCLM z) := by
        rw [liftCLM_sub, diagCLM_sub, liftCLM_const, diagCLM_const]; abel
      rw [e, sub_apply]
    rw [h3]
    have := norm_sub_norm_le (diagCLM (fun a => ζ - z a) x) ((liftCLM Ψ w - diagCLM z) x)
    nlinarith [norm_nonneg x]
  have hRt_inv : liftCLM Ψ (fun a => ζ - w a) * Rt = 1 :=
    mul_liftCLM_inv Ψ (fun a => ζ - w a) hne
  have hRt_inv' : Rt * liftCLM Ψ (fun a => ζ - w a) = 1 :=
    liftCLM_inv_mul Ψ (fun a => ζ - w a) hne
  have hR_inv : diagCLM (fun a => ζ - z a) * R = 1 := by
    rw [hR, ← diagCLM_mul]; simp_rw [mul_inv_cancel₀ (hnez _)]; exact diagCLM_one
  have hRtn : ‖Rt‖ ≤ 2 / ρ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    have h1 := hlow (Rt u)
    have h2 : liftCLM Ψ (fun a => ζ - w a) (Rt u) = u := by
      rw [← mul_apply_eq_comp, hRt_inv]; rfl
    rw [h2] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ hρ]
    nlinarith
  have hRn : ‖R‖ ≤ 1 / ρ := by
    refine norm_diagCLM_le (by positivity) fun a => ?_
    rw [norm_inv, one_div]
    exact inv_anti₀ hρ (hζ a)
  refine ⟨hne, hRtn, hRn, ?_⟩
  -- the resolvent identity `R̃ − R = R̃ (Z̃ − Z) R`
  have hid : Rt - R = Rt * (liftCLM Ψ w - diagCLM z) * R := by
    have e : liftCLM Ψ w - diagCLM z =
        diagCLM (fun a => ζ - z a) - liftCLM Ψ (fun a => ζ - w a) := by
      rw [liftCLM_sub, diagCLM_sub, liftCLM_const, diagCLM_const]; abel
    rw [e, mul_sub, sub_mul, mul_assoc, hR_inv, hRt_inv', mul_one, one_mul]
  rw [hid]
  calc ‖Rt * (liftCLM Ψ w - diagCLM z) * R‖ ≤ ‖Rt‖ * ‖liftCLM Ψ w - diagCLM z‖ * ‖R‖ := by
        refine (norm_mul_le _ _).trans ?_
        gcongr
        exact norm_mul_le _ _
    _ ≤ (2 / ρ) * γ * (1 / ρ) := by gcongr
    _ = 2 * γ / ρ ^ 2 := by field_simp

/-! ### Products of lifted factors -/

lemma liftCLM_prod_succ {N : ℕ} (f : Fin (N + 1) → ι → ℂ) :
    liftCLM Ψ (fun a => ∏ l, f l a) =
      liftCLM Ψ (f 0) * liftCLM Ψ (fun a => ∏ l : Fin N, f l.succ a) := by
  rw [← liftCLM_mul]; simp_rw [Fin.prod_univ_succ]

/-- Telescoping for products of lifted factors against products of diagonal factors. -/
lemma prod_lift_bounds : ∀ (N : ℕ) (f g : Fin N → ι → ℂ) {A δ : ℝ}, 0 ≤ A →
    (∀ l, ‖liftCLM Ψ (f l)‖ ≤ A) → (∀ l, ‖diagCLM (g l)‖ ≤ A) →
    (∀ l, ‖liftCLM Ψ (f l) - diagCLM (g l)‖ ≤ δ) →
    ‖liftCLM Ψ (fun a => ∏ l, f l a)‖ ≤ A ^ N ∧
      ‖liftCLM Ψ (fun a => ∏ l, f l a) - diagCLM (fun a => ∏ l, g l a)‖ ≤ N * A ^ (N - 1) * δ
  | 0, f, g, A, δ, _, _, _, _ => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty, pow_zero, CharP.cast_eq_zero, zero_mul]
    rw [liftCLM_one, diagCLM_one, sub_self, norm_zero]
    exact ⟨ContinuousLinearMap.norm_id_le, le_rfl⟩
  | N + 1, f, g, A, δ, hA, hf, hg, hfg => by
    obtain ⟨ih1, ih2⟩ := prod_lift_bounds N (fun l => f l.succ) (fun l => g l.succ) hA
      (fun l => hf l.succ) (fun l => hg l.succ) (fun l => hfg l.succ)
    have hδ : 0 ≤ δ := (norm_nonneg _).trans (hfg 0)
    have hgprod : diagCLM (fun a => ∏ l, g l a) =
        diagCLM (g 0) * diagCLM (fun a => ∏ l : Fin N, g l.succ a) := by
      rw [← diagCLM_mul]; simp_rw [Fin.prod_univ_succ]
    rw [liftCLM_prod_succ, hgprod]
    set P := liftCLM Ψ (fun a => ∏ l : Fin N, f l.succ a)
    set Q := diagCLM (fun a => ∏ l : Fin N, g l.succ a)
    constructor
    · calc ‖liftCLM Ψ (f 0) * P‖ ≤ ‖liftCLM Ψ (f 0)‖ * ‖P‖ := norm_mul_le _ _
        _ ≤ A * A ^ N := by gcongr; exact hf 0
        _ = A ^ (N + 1) := by ring
    · have e : liftCLM Ψ (f 0) * P - diagCLM (g 0) * Q =
          (liftCLM Ψ (f 0) - diagCLM (g 0)) * P + diagCLM (g 0) * (P - Q) := by
        rw [sub_mul, mul_sub]; abel
      rw [e]
      have hkey : δ * A ^ N + A * (N * A ^ (N - 1) * δ) = ((N + 1 : ℕ) : ℝ) * A ^ N * δ := by
        rcases N with _ | N
        · simp
        · simp only [Nat.add_sub_cancel]; push_cast; ring
      calc ‖(liftCLM Ψ (f 0) - diagCLM (g 0)) * P + diagCLM (g 0) * (P - Q)‖
          ≤ ‖liftCLM Ψ (f 0) - diagCLM (g 0)‖ * ‖P‖ + ‖diagCLM (g 0)‖ * ‖P - Q‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
        _ ≤ δ * A ^ N + A * (N * A ^ (N - 1) * δ) := by
            gcongr
            · exact hfg 0
            · exact hg 0
        _ = ((N + 1 : ℕ) : ℝ) * A ^ (N + 1 - 1) * δ := by rw [hkey, Nat.add_sub_cancel]

end CriticalCounting.Walks.Prop31.FC
