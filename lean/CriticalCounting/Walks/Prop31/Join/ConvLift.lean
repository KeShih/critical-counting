import CriticalCounting.Walks.Prop31.Join.ConvTanh

/-!
# Join/ConvLift: the lifted conversion factors are bounded (B3 S8.33(b,c), via L7's FC)

Paper (§8, end): "Live angles are uniformly separated from zero by (eq:map). On each product of the
separated live and zero ranges with a live argument, this divided difference is bounded away from
zero. Use its reciprocal there and zero at the zero pair. Disjoint contours and (eq:trial) bound the
lifted conversion factors. Same-sign commutation places them outside the tested difference."

This file discharges the hypothesis `ConvBound` of `Convert.lean` in lane L7's setting (lifts
`liftCLM Ψ g = Ψ ∘ diag g ∘ Ψ⁻¹` on `EuclideanSpace ℂ ι`), from the closeness
`‖Ỹ^i − Y^i‖ ≤ γ ≤ γ₀` of the two lifted angles (the operator-norm form of (eq:trial), B3 S8.6).

## Route (avoids two-variable holomorphy)

* `m̃` is `C γ`-close to `m` (`mlift_close`, `ConvTanh.lean`).
* The zero/live indicator `χ(Y) = 1[Y ≠ 0]` on `{0} ∪ [y₀, A]` is lifted by L7's **multi-rectangle**
  FC.8′ (`mlifted_fun_bounds`, `κ` locally constant on two disjoint rectangles): `chi_close`.
* `m̄ = m − (1−χ¹)(1−χ²)` equals `m` off the zero pair and `−1` at it, so `|m̄| ≥ μ = min(tanh(y₀/2), 1)`
  on `R`; `m̃̄` is `C γ`-close to `m̄`, hence `‖m̃̄⁻¹‖ ≤ 2/μ` (L7's `resolvent_bounds`); and
  `r = m̄⁻¹ + (1−χ¹)(1−χ²)` on `R` (`rConv_eq`).

## Main results

* **`conv_lift_bounds`**: `∃ γ₀ > 0, ∃ C_r C_m` (depending on `y₀, A` only), for every `ι`, `Ψ`, symbols
  `Y¹, Y²` with values in `{0} ∪ [y₀, A]` and `‖liftCLM Ψ Y^i − diag Y^i‖ ≤ γ ≤ γ₀`:
  `‖liftCLM Ψ (r(Y¹,Y²))‖ ≤ C_r` and `‖liftCLM Ψ (m(Y¹,Y²))‖ ≤ C_m`.
* **`convert_le_clm`, `convert_le_clm'`**: the conversion inequalities of S8.33(c) for same-`Ψ` lifts:
  `‖g̃ (Ỹ² − Ỹ¹) u‖ ≤ ‖r̃‖ ‖g̃ (ℓ(Ỹ²) − ℓ(Ỹ¹)) u‖` and conversely with `‖m̃‖`.

## Deviations

* Constants are existential (from L7's compactness-based FC.8 and explicit FC.8′ constants).
* The bridge from L8's abstract `Sec8.LiftSys` to `liftCLM Ψ` (needed to turn this into `ConvBound`
  for a `LiftSys`) is assembly work (lane L6's lifts).
-/

noncomputable section

set_option linter.unusedSectionVars false

universe u

namespace CriticalCounting.Walks.Prop31.Join

open Finset FC
open scoped ComplexConjugate

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

local notation "E" => EuclideanSpace ℂ ι

/-! ### The zero/live indicator, lifted by disjoint contours (FC.8′) -/

/-- The zero/live indicator as a complex symbol: `0` below `y₀/2`, `1` above. -/
def chiC (y₀ Y : ℝ) : ℂ := if Y < y₀ / 2 then 0 else 1

/-- The same on `ℂ¹`, by the real part. -/
def kchi (y₀ : ℝ) (ζ : Fin 1 → ℂ) : ℂ := if (ζ 0).re < y₀ / 2 then 0 else 1

/-- The two half-planes `Re < y₀/2`, `Re > y₀/2`. -/
def chiU (y₀ : ℝ) : Set (Fin 1 → ℂ) := {ζ | (ζ 0).re < y₀ / 2} ∪ {ζ | y₀ / 2 < (ζ 0).re}

lemma isOpen_chiU (y₀ : ℝ) : IsOpen (chiU y₀) :=
  (isOpen_lt (Complex.continuous_re.comp (continuous_apply 0)) continuous_const).union
    (isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_apply 0)))

lemma diffOn_kchi (y₀ : ℝ) : DifferentiableOn ℂ (kchi y₀) (chiU y₀) := by
  intro ζ hζ
  apply DifferentiableAt.differentiableWithinAt
  rcases hζ with h | h
  · have hev : kchi y₀ =ᶠ[nhds ζ] fun _ => 0 :=
      Filter.eventually_of_mem ((isOpen_lt (Complex.continuous_re.comp (continuous_apply 0))
        continuous_const).mem_nhds h) fun ξ hξ => if_pos hξ
    exact (differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq hev
  · have hev : kchi y₀ =ᶠ[nhds ζ] fun _ => 1 :=
      Filter.eventually_of_mem ((isOpen_lt continuous_const
        (Complex.continuous_re.comp (continuous_apply 0))).mem_nhds h)
        fun ξ (hξ : y₀ / 2 < (ξ 0).re) => if_neg (not_lt.mpr hξ.le)
    exact (differentiableAt_const (1 : ℂ)).congr_of_eventuallyEq hev

/-- The intervals `{0}` and `[y₀, A]` (one coordinate). -/
def chiLo (y₀ : ℝ) : (l : Fin 1) → Fin ((fun _ => 2) l) → ℝ := fun _ => ![0, y₀]
/-- Upper ends of the intervals. -/
def chiHi (A : ℝ) : (l : Fin 1) → Fin ((fun _ => 2) l) → ℝ := fun _ => ![0, A]

/-- The FC.8′ constants of the indicator. -/
def chiK0 (y₀ A : ℝ) : ℝ := mK0 (chiLo y₀) (chiHi A) (y₀ / 4)
/-- The FC.8′ difference constant of the indicator. -/
def chiK1 (y₀ A : ℝ) : ℝ := mK1 (chiLo y₀) (chiHi A) (y₀ / 4)

lemma chi_hlh {y₀ A : ℝ} (_hy₀ : 0 < y₀) (hA : y₀ ≤ A) :
    ∀ l k, chiLo y₀ l k ≤ chiHi A l k := by
  intro l k; fin_cases k <;> simp [chiLo, chiHi]; linarith

lemma chiK0_nonneg {y₀ A : ℝ} (hy₀ : 0 < y₀) (hA : y₀ ≤ A) : 0 ≤ chiK0 y₀ A :=
  mK0_nonneg (by positivity) (chi_hlh hy₀ hA)

lemma chiK1_nonneg {y₀ A : ℝ} (hy₀ : 0 < y₀) (hA : y₀ ≤ A) : 0 ≤ chiK1 y₀ A :=
  mK1_nonneg (by positivity) (chi_hlh hy₀ hA)

/-- **The lifted indicator** (FC.8′, disjoint contours around `{0}` and `[y₀, A]`). -/
theorem chi_close {y₀ A : ℝ} (hy₀ : 0 < y₀) (hA : y₀ ≤ A) (Ψ : E ≃L[ℂ] E) (Y : ι → ℝ)
    (hY : ∀ a, InK y₀ (Y a) ∧ Y a ≤ A) {γ : ℝ} (hγ : γ ≤ y₀ / 8)
    (hc : ‖liftCLM Ψ (fun a => (Y a : ℂ)) - diagCLM (fun a => (Y a : ℂ))‖ ≤ γ) :
    ‖liftCLM Ψ (fun a => chiC y₀ (Y a))‖ ≤ chiK0 y₀ A ∧
      ‖liftCLM Ψ (fun a => chiC y₀ (Y a)) - diagCLM (fun a => chiC y₀ (Y a))‖
        ≤ chiK1 y₀ A * γ := by
  have hρ : (0 : ℝ) < y₀ / 4 := by positivity
  have hsep : Sep (chiLo y₀) (chiHi A) (y₀ / 4) := by
    intro l k k' hkk
    fin_cases k <;> fin_cases k' <;> simp [chiLo, chiHi] at hkk ⊢
    · left; linarith
    · right; linarith
  have hz : ∀ (l : Fin 1) (a : ι), ∃ k, (fun _ => Y) l a ∈ Set.Icc (chiLo y₀ l k) (chiHi A l k) := by
    intro l a
    rcases (hY a).1 with h | h
    · exact ⟨0, by simp [chiLo, chiHi, h]⟩
    · exact ⟨1, by simp [chiLo, chiHi]; exact ⟨h, (hY a).2⟩⟩
  have hRU : mRect (chiLo y₀) (chiHi A) (y₀ / 4) ⊆ chiU y₀ := by
    intro ζ hζ
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hζ
    have h0 := (hk 0).1
    have key : ∀ j : Fin 2, ∀ x : ℝ, ![0, y₀] j - y₀ / 4 ≤ x → x ≤ ![0, A] j + y₀ / 4 →
        x < y₀ / 2 ∨ y₀ / 2 < x := by
      intro j x h1 h2
      fin_cases j
      · left; simp at h2; linarith
      · right; simp at h1; linarith
    rcases key (k 0) (ζ 0).re h0.1 h0.2 with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hM : ∀ ζ ∈ mBdry (chiLo y₀) (chiHi A) (y₀ / 4), ‖kchi y₀ ζ‖ ≤ 1 := by
    intro ζ _; unfold kchi; split_ifs <;> simp
  have h := mlifted_fun_bounds Ψ hρ (by linarith) zero_le_one (chi_hlh hy₀ hA) hsep
    (fun _ => Y) (fun _ a => (Y a : ℂ)) hz (fun _ => hc) (isOpen_chiU y₀) hRU (diffOn_kchi y₀) hM
  have hfun : (fun a => kchi y₀ (fun _ : Fin 1 => (Y a : ℂ))) = fun a => chiC y₀ (Y a) := by
    funext a; simp [kchi, chiC]
  simp only [hfun, mul_one] at h
  exact ⟨h.1, h.2⟩

/-! ### Assembly: the lifted conversion factors are bounded -/

lemma norm_mul_sub_le {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (X X' Y Y' : F →L[ℂ] F) {a b α β : ℝ} (hX : ‖X - X'‖ ≤ a) (hX' : ‖X'‖ ≤ α)
    (hY : ‖Y - Y'‖ ≤ b) (hY' : ‖Y'‖ ≤ β) : ‖X * Y - X' * Y'‖ ≤ a * (β + b) + α * b := by
  have hY1 : ‖Y‖ ≤ β + b := by
    calc ‖Y‖ = ‖Y' + (Y - Y')‖ := by rw [add_sub_cancel]
      _ ≤ ‖Y'‖ + ‖Y - Y'‖ := norm_add_le _ _
      _ ≤ β + b := add_le_add hY' hY
  have e : X * Y - X' * Y' = (X - X') * Y + X' * (Y - Y') := by noncomm_ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_mul_le _ _).trans (mul_le_mul hX hY1 (norm_nonneg _) ((norm_nonneg _).trans hX))
  · exact (norm_mul_le _ _).trans (mul_le_mul hX' hY (norm_nonneg _) ((norm_nonneg _).trans hX'))

lemma lift_one_sub (Ψ : E ≃L[ℂ] E) (c : ι → ℂ) :
    liftCLM Ψ (fun a => 1 - c a) = 1 - liftCLM Ψ c := by
  rw [liftCLM_sub Ψ (fun _ => 1) c, liftCLM_one]

lemma chiC_of_InK {y₀ Y : ℝ} (hy₀ : 0 < y₀) (h : InK y₀ Y) :
    (Y = 0 ∧ chiC y₀ Y = 0) ∨ (y₀ ≤ Y ∧ chiC y₀ Y = 1) := by
  rcases h with h | h
  · left; refine ⟨h, ?_⟩; rw [chiC, if_pos (by rw [h]; linarith)]
  · right; refine ⟨h, ?_⟩; rw [chiC, if_neg (by linarith)]

/-- Pointwise facts on `R = ({0} ∪ [y₀,∞))²`: `|m̄| ≥ min(tanh(y₀/2), 1)` and `r = m̄⁻¹ + e`. -/
lemma rConv_eq {y₀ Y₁ Y₂ : ℝ} (hy₀ : 0 < y₀) (h₁ : InK y₀ Y₁) (h₂ : InK y₀ Y₂) :
    min (Real.tanh (y₀ / 2)) 1 ≤
        ‖((mDiv Y₁ Y₂ : ℝ) : ℂ) - (1 - chiC y₀ Y₁) * (1 - chiC y₀ Y₂)‖ ∧
      ((rConv Y₁ Y₂ : ℝ) : ℂ) = (0 - -(((mDiv Y₁ Y₂ : ℝ) : ℂ) -
          (1 - chiC y₀ Y₁) * (1 - chiC y₀ Y₂)))⁻¹ + (1 - chiC y₀ Y₁) * (1 - chiC y₀ Y₂) := by
  have ht := tanh_half_pos hy₀
  by_cases h0 : Y₁ = 0 ∧ Y₂ = 0
  · obtain ⟨e1, e2⟩ := h0
    subst e1; subst e2
    have hc : chiC y₀ 0 = 0 := by rw [chiC, if_pos (by linarith)]
    have hm : mDiv 0 0 = 0 := by simp [mDiv]
    simp only [hc, hm, rConv, and_self, if_true]
    norm_num
  · have hm := mDiv_ne_zero_of_InK hy₀ h₁ h₂ h0
    have he : (1 - chiC y₀ Y₁) * (1 - chiC y₀ Y₂) = 0 := by
      rcases chiC_of_InK hy₀ h₁ with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;>
        rcases chiC_of_InK hy₀ h₂ with ⟨a2, b2⟩ | ⟨a2, b2⟩
      · exact absurd ⟨a1, a2⟩ h0
      all_goals simp [b1, b2]
    rw [he, sub_zero, add_zero, zero_sub, neg_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (by linarith)]
    refine ⟨(min_le_left _ _).trans (by linarith), ?_⟩
    rw [rConv, if_neg h0]; push_cast; ring

/-- **S8.33(c), the lifted conversion factors are bounded** (lane L7's lifts): there are `γ₀ > 0`
and `C_r, C_m` depending only on `y₀, A` such that for all `ι`, `Ψ` and symbols `Y¹, Y²` with
values in `{0} ∪ [y₀, A]` and `‖liftCLM Ψ Y^i − diag Y^i‖ ≤ γ ≤ γ₀`:
`‖r̃‖ ≤ C_r`, `‖m̃‖ ≤ C_m`. -/
theorem conv_lift_bounds {y₀ A : ℝ} (hy₀ : 0 < y₀) (hA : y₀ ≤ A) :
    ∃ γ₀ > 0, ∃ Cr Cm : ℝ, ∀ {ι' : Type u} [Fintype ι'] [DecidableEq ι']
      (Ψ : EuclideanSpace ℂ ι' ≃L[ℂ] EuclideanSpace ℂ ι') (Y₁ Y₂ : ι' → ℝ) (γ : ℝ), γ ≤ γ₀ →
      (∀ a, InK y₀ (Y₁ a) ∧ Y₁ a ≤ A) → (∀ a, InK y₀ (Y₂ a) ∧ Y₂ a ≤ A) →
      ‖liftCLM Ψ (fun a => (Y₁ a : ℂ)) - diagCLM (fun a => (Y₁ a : ℂ))‖ ≤ γ →
      ‖liftCLM Ψ (fun a => (Y₂ a : ℂ)) - diagCLM (fun a => (Y₂ a : ℂ))‖ ≤ γ →
      ‖liftCLM Ψ (fun a => ((rConv (Y₁ a) (Y₂ a) : ℝ) : ℂ))‖ ≤ Cr ∧
        ‖liftCLM Ψ (fun a => ((mDiv (Y₁ a) (Y₂ a) : ℝ) : ℂ))‖ ≤ Cm := by
  have hA0 : 0 ≤ A := by linarith
  obtain ⟨Ct, hCt, γt, hγt, hm⟩ := mlift_close.{u} hA0
  set K1 := chiK1 y₀ A
  have hK1 : 0 ≤ K1 := chiK1_nonneg hy₀ hA
  set μ := min (Real.tanh (y₀ / 2)) 1 with hμdef
  have hμ : 0 < μ := lt_min (tanh_half_pos hy₀) one_pos
  set γ₀ := min (min γt (y₀ / 8)) (min (1 / (K1 + 1)) (μ / (2 * (2 * Ct + 3 * K1 + 1))))
    with hγ₀def
  have hγ₀ : 0 < γ₀ := by
    refine lt_min (lt_min hγt (by positivity)) (lt_min (by positivity) (by positivity))
  refine ⟨γ₀, hγ₀, 2 / μ + 4, 2 + 2 * Ct * γ₀, ?_⟩
  intro ι' _ _ Ψ Y₁ Y₂ γ hγ hY₁ hY₂ hc₁ hc₂
  have hγ0 : 0 ≤ γ := (norm_nonneg _).trans hc₁
  have hγa : γ ≤ γt := hγ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hγb : γ ≤ y₀ / 8 := hγ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hγc : γ ≤ 1 / (K1 + 1) := hγ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγd : γ ≤ μ / (2 * (2 * Ct + 3 * K1 + 1)) :=
    hγ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hK1γ : K1 * γ ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hγc hK1
    calc K1 * γ ≤ K1 * (1 / (K1 + 1)) := this
      _ ≤ 1 := by rw [mul_one_div, div_le_one (by linarith)]; linarith
  have hErr : (2 * Ct + 3 * K1) * γ ≤ μ / 2 := by
    have hpos : 0 < 2 * (2 * Ct + 3 * K1 + 1) := by positivity
    have := (le_div_iff₀ hpos).mp hγd
    nlinarith
  have hIcc₁ : ∀ a, Y₁ a ∈ Set.Icc 0 A := fun a => by
    rcases (hY₁ a).1 with h | h
    · rw [h]; exact ⟨le_rfl, hA0⟩
    · exact ⟨by linarith, (hY₁ a).2⟩
  have hIcc₂ : ∀ a, Y₂ a ∈ Set.Icc 0 A := fun a => by
    rcases (hY₂ a).1 with h | h
    · rw [h]; exact ⟨le_rfl, hA0⟩
    · exact ⟨by linarith, (hY₂ a).2⟩
  -- the divided difference
  have hmc := hm Ψ Y₁ Y₂ γ hγ0 hγa hIcc₁ hIcc₂ hc₁ hc₂
  -- the indicators
  obtain ⟨-, hχ₁⟩ := chi_close hy₀ hA Ψ Y₁ hY₁ hγb hc₁
  obtain ⟨-, hχ₂⟩ := chi_close hy₀ hA Ψ Y₂ hY₂ hγb hc₂
  set c₁ : ι' → ℂ := fun a => chiC y₀ (Y₁ a)
  set c₂ : ι' → ℂ := fun a => chiC y₀ (Y₂ a)
  have hc01 : ∀ (c : ι' → ℂ), (∀ a, c a = 0 ∨ c a = 1) →
      ‖(1 : EuclideanSpace ℂ ι' →L[ℂ] EuclideanSpace ℂ ι') - diagCLM c‖ ≤ 1 := by
    intro c hc
    rw [← liftCLM_refl, ← lift_one_sub, liftCLM_refl]
    refine norm_diagCLM_le zero_le_one fun a => ?_
    rcases hc a with h | h <;> simp [h]
  have hcv : ∀ (Y : ι' → ℝ), (∀ a, InK y₀ (Y a) ∧ Y a ≤ A) →
      ∀ a, chiC y₀ (Y a) = 0 ∨ chiC y₀ (Y a) = 1 := fun Y hY a => by
    rcases chiC_of_InK hy₀ (hY a).1 with ⟨-, h⟩ | ⟨-, h⟩
    · exact Or.inl h
    · exact Or.inr h
  set e : ι' → ℂ := fun a => (1 - c₁ a) * (1 - c₂ a)
  have hLe : ∀ Φ : EuclideanSpace ℂ ι' ≃L[ℂ] EuclideanSpace ℂ ι',
      liftCLM Φ e = (1 - liftCLM Φ c₁) * (1 - liftCLM Φ c₂) := fun Φ => by
    rw [liftCLM_mul Φ (fun a => 1 - c₁ a) (fun a => 1 - c₂ a), lift_one_sub, lift_one_sub]
  have hDe : diagCLM e = (1 - diagCLM c₁) * (1 - diagCLM c₂) := by
    rw [← liftCLM_refl, hLe, liftCLM_refl, liftCLM_refl]
  have hdiff : ∀ c : ι' → ℂ, (1 - liftCLM Ψ c) - (1 - diagCLM c) = -(liftCLM Ψ c - diagCLM c) :=
    fun c => by abel
  have he_close : ‖liftCLM Ψ e - diagCLM e‖ ≤ K1 * γ * (1 + K1 * γ) + 1 * (K1 * γ) := by
    rw [hLe, hDe]
    refine norm_mul_sub_le _ _ _ _ ?_ (hc01 c₁ (hcv Y₁ hY₁)) ?_ (hc01 c₂ (hcv Y₂ hY₂))
    · rw [hdiff, norm_neg]; exact hχ₁
    · rw [hdiff, norm_neg]; exact hχ₂
  have he_norm : ‖liftCLM Ψ e‖ ≤ 4 := by
    have h1 : ‖(1 : EuclideanSpace ℂ ι' →L[ℂ] EuclideanSpace ℂ ι') - liftCLM Ψ c₁‖ ≤ 2 := by
      have := norm_add_le ((1 : EuclideanSpace ℂ ι' →L[ℂ] EuclideanSpace ℂ ι') - diagCLM c₁)
        (-(liftCLM Ψ c₁ - diagCLM c₁))
      rw [show (1 : EuclideanSpace ℂ ι' →L[ℂ] EuclideanSpace ℂ ι') - diagCLM c₁ +
          -(liftCLM Ψ c₁ - diagCLM c₁) = 1 - liftCLM Ψ c₁ by abel, norm_neg] at this
      linarith [hc01 c₁ (hcv Y₁ hY₁)]
    have h2 : ‖(1 : EuclideanSpace ℂ ι' →L[ℂ] EuclideanSpace ℂ ι') - liftCLM Ψ c₂‖ ≤ 2 := by
      have := norm_add_le ((1 : EuclideanSpace ℂ ι' →L[ℂ] EuclideanSpace ℂ ι') - diagCLM c₂)
        (-(liftCLM Ψ c₂ - diagCLM c₂))
      rw [show (1 : EuclideanSpace ℂ ι' →L[ℂ] EuclideanSpace ℂ ι') - diagCLM c₂ +
          -(liftCLM Ψ c₂ - diagCLM c₂) = 1 - liftCLM Ψ c₂ by abel, norm_neg] at this
      linarith [hc01 c₂ (hcv Y₂ hY₂)]
    rw [hLe]
    calc _ ≤ ‖(1 : EuclideanSpace ℂ ι' →L[ℂ] EuclideanSpace ℂ ι') - liftCLM Ψ c₁‖ *
          ‖(1 : EuclideanSpace ℂ ι' →L[ℂ] EuclideanSpace ℂ ι') - liftCLM Ψ c₂‖ := norm_mul_le _ _
      _ ≤ 2 * 2 := mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
      _ = 4 := by norm_num
  -- m̄ = m − e and its inverse
  set mC : ι' → ℂ := fun a => ((mDiv (Y₁ a) (Y₂ a) : ℝ) : ℂ)
  set nb : ι' → ℂ := fun a => -(mC a - e a)
  have hnb_close : ‖liftCLM Ψ nb - diagCLM nb‖ ≤ μ / 2 := by
    have hL : ∀ Φ : EuclideanSpace ℂ ι' ≃L[ℂ] EuclideanSpace ℂ ι',
        liftCLM Φ nb = -(liftCLM Φ mC - liftCLM Φ e) := fun Φ => by
      rw [show nb = fun a => (-1 : ℂ) * (fun a => mC a - e a) a from by funext a; simp [nb],
        liftCLM_smul, liftCLM_sub]
      ext1 u; simp
    have hD : diagCLM nb = -(diagCLM mC - diagCLM e) := by
      rw [← liftCLM_refl, hL, liftCLM_refl, liftCLM_refl]
    rw [hL Ψ, hD, show -(liftCLM Ψ mC - liftCLM Ψ e) - -(diagCLM mC - diagCLM e)
        = -((liftCLM Ψ mC - diagCLM mC) - (liftCLM Ψ e - diagCLM e)) by abel, norm_neg]
    refine (norm_sub_le _ _).trans ?_
    have h1 := hmc
    nlinarith [he_close, hK1γ, mul_nonneg hK1 hγ0]
  obtain ⟨-, hinv, -, -⟩ := resolvent_bounds Ψ nb nb hμ le_rfl hnb_close (ζ := 0) fun b => by
    rw [zero_sub, norm_neg]
    simp only [nb, norm_neg]
    exact (rConv_eq hy₀ (hY₁ b).1 (hY₂ b).1).1
  have hr_eq : (fun a => ((rConv (Y₁ a) (Y₂ a) : ℝ) : ℂ)) = fun a => (0 - nb a)⁻¹ + e a := by
    funext a
    exact (rConv_eq hy₀ (hY₁ a).1 (hY₂ a).1).2
  refine ⟨?_, ?_⟩
  · rw [hr_eq, liftCLM_add]
    refine (norm_add_le _ _).trans ?_
    linarith [hinv, he_norm]
  · have hDm : ‖diagCLM mC‖ ≤ 2 := norm_diagCLM_le (by norm_num) fun a => by
      simp only [mC, Complex.norm_real, Real.norm_eq_abs]; exact abs_mDiv_le _ _
    calc ‖liftCLM Ψ mC‖ = ‖diagCLM mC + (liftCLM Ψ mC - diagCLM mC)‖ := by rw [add_sub_cancel]
      _ ≤ ‖diagCLM mC‖ + ‖liftCLM Ψ mC - diagCLM mC‖ := norm_add_le _ _
      _ ≤ 2 + 2 * Ct * γ₀ := by
          refine add_le_add hDm (hmc.trans ?_)
          exact mul_le_mul_of_nonneg_left hγ (by positivity)

/-- **S8.33(c), conversion** for lane L7's lifts: for every symbol `g`,
`‖g̃ (Ỹ² − Ỹ¹) u‖ ≤ ‖r̃‖ ‖g̃ (ℓ(Ỹ²) − ℓ(Ỹ¹)) u‖`. -/
theorem convert_le_clm (Ψ : E ≃L[ℂ] E) {y₀ : ℝ} (hy₀ : 0 < y₀) {Y₁ Y₂ : ι → ℝ}
    (h₁ : ∀ a, InK y₀ (Y₁ a)) (h₂ : ∀ a, InK y₀ (Y₂ a)) {Cr : ℝ}
    (hr : ‖liftCLM Ψ (fun a => ((rConv (Y₁ a) (Y₂ a) : ℝ) : ℂ))‖ ≤ Cr) (g : ι → ℂ) (u : E) :
    ‖liftCLM Ψ g ((liftCLM Ψ (fun a => (Y₂ a : ℂ)) - liftCLM Ψ (fun a => (Y₁ a : ℂ))) u)‖
      ≤ Cr * ‖liftCLM Ψ g ((liftCLM Ψ (fun a => (ell (Y₂ a) : ℂ))
          - liftCLM Ψ (fun a => (ell (Y₁ a) : ℂ))) u)‖ := by
  have hid : liftCLM Ψ (fun a => (Y₂ a : ℂ)) - liftCLM Ψ (fun a => (Y₁ a : ℂ))
      = liftCLM Ψ (fun a => ((rConv (Y₁ a) (Y₂ a) : ℝ) : ℂ)) *
        (liftCLM Ψ (fun a => (ell (Y₂ a) : ℂ)) - liftCLM Ψ (fun a => (ell (Y₁ a) : ℂ))) := by
    rw [← liftCLM_sub, ← liftCLM_sub, ← liftCLM_mul]
    congr 1; funext a
    have := sub_eq_rConv hy₀ (h₁ a) (h₂ a)
    exact_mod_cast this
  rw [hid]
  set D := liftCLM Ψ (fun a => (ell (Y₂ a) : ℂ)) - liftCLM Ψ (fun a => (ell (Y₁ a) : ℂ))
  set R := liftCLM Ψ (fun a => ((rConv (Y₁ a) (Y₂ a) : ℝ) : ℂ))
  calc ‖liftCLM Ψ g ((R * D) u)‖ = ‖(liftCLM Ψ g * R) (D u)‖ := rfl
    _ = ‖(R * liftCLM Ψ g) (D u)‖ := by rw [liftCLM_comm]
    _ = ‖R (liftCLM Ψ g (D u))‖ := rfl
    _ ≤ Cr * ‖liftCLM Ψ g (D u)‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _))

/-- **S8.33(c), converse conversion**: `‖g̃ (ℓ(Ỹ²) − ℓ(Ỹ¹)) u‖ ≤ ‖m̃‖ ‖g̃ (Ỹ² − Ỹ¹) u‖`. -/
theorem convert_le_clm' (Ψ : E ≃L[ℂ] E) {Y₁ Y₂ : ι → ℝ} {Cm : ℝ}
    (hm : ‖liftCLM Ψ (fun a => ((mDiv (Y₁ a) (Y₂ a) : ℝ) : ℂ))‖ ≤ Cm) (g : ι → ℂ) (u : E) :
    ‖liftCLM Ψ g ((liftCLM Ψ (fun a => (ell (Y₂ a) : ℂ))
        - liftCLM Ψ (fun a => (ell (Y₁ a) : ℂ))) u)‖
      ≤ Cm * ‖liftCLM Ψ g ((liftCLM Ψ (fun a => (Y₂ a : ℂ))
          - liftCLM Ψ (fun a => (Y₁ a : ℂ))) u)‖ := by
  have hid : liftCLM Ψ (fun a => (ell (Y₂ a) : ℂ)) - liftCLM Ψ (fun a => (ell (Y₁ a) : ℂ))
      = liftCLM Ψ (fun a => ((mDiv (Y₁ a) (Y₂ a) : ℝ) : ℂ)) *
        (liftCLM Ψ (fun a => (Y₂ a : ℂ)) - liftCLM Ψ (fun a => (Y₁ a : ℂ))) := by
    rw [← liftCLM_sub, ← liftCLM_sub, ← liftCLM_mul]
    congr 1; funext a
    have := ell_sub_eq (Y₁ a) (Y₂ a)
    exact_mod_cast this
  rw [hid]
  set D := liftCLM Ψ (fun a => (Y₂ a : ℂ)) - liftCLM Ψ (fun a => (Y₁ a : ℂ))
  set R := liftCLM Ψ (fun a => ((mDiv (Y₁ a) (Y₂ a) : ℝ) : ℂ))
  calc ‖liftCLM Ψ g ((R * D) u)‖ = ‖(liftCLM Ψ g * R) (D u)‖ := rfl
    _ = ‖(R * liftCLM Ψ g) (D u)‖ := by rw [liftCLM_comm]
    _ = ‖R (liftCLM Ψ g (D u))‖ := rfl
    _ ≤ Cm * ‖liftCLM Ψ g (D u)‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _))

end CriticalCounting.Walks.Prop31.Join
