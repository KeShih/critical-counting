import CriticalCounting.Walks.Prop31.Sec8.Ops
import CriticalCounting.Walks.Prop31.FC.AO

/-!
# Sec8/TransFC: the functional-calculus interface `LiftFC` on a lift system (B3 I-FC)

Lane L8, sub-task "transverse". Paper (§7, "Checking the perturbation bounds"; §8, tex 630–636):

> … by the product Cauchy formula and Neumann series on contours inside the tubes.

Blueprint B3 §2, **I-FC**: "Let `X = (X_1..X_k)` be commuting real diagonal operators with values in
a compact real set `R`, `X̃` commuting operators with `‖X̃_l − X_l‖ ≤ γ`, and `g` holomorphic with
`|g| ≤ M` on the complex `r`-neighbourhood `R_r` of `R`, `r ≥ 4γ`. Then `‖g(X̃)‖ ≤ C_k M` and
`‖g(X̃) − g(X)‖ ≤ C_k M γ / r`." (Review R-B3 m5: the constants depend on `r`; L7's FC.8 gives
`K₀ = ∏_l |Γ_l|/(πρ)`, `K₁ = (N/ρ) K₀`.)

## The interface

`LiftFC Λ` (**cross-lane**, to be discharged at assembly from L7's `FC.lifted_fun_bounds` and the
unitary bridge `EuclideanSpace ℂ ι` ↔ weighted `ℓ²`): for every sign `s`, every family of real
symbols `X_l` (`l : Fin N`) with values in a box `∏_l [lo_l, hi_l]` whose lifts have operator-norm
errors `‖X̃^s_l − X_l‖ ≤ γ ≤ ρ/4`, and every `κ` holomorphic on an open set containing the
polyrectangle `polyRect lo hi ρ` and bounded by `M` on its contours `polyBdry lo hi ρ`:
`‖Λ.L s (κ ∘ X)‖ ≤ K₀ M` and `‖Λ.L s (κ ∘ X) − diag(κ ∘ X)‖ ≤ K₁ M γ` (operator norms on the
weighted `ℓ²` space of `Ops.lean`). The lifted function `κ(X̃)` is by definition the lift of the
composed symbol `κ ∘ X` (I-Lift(c)), as everywhere in this lane.

Remark for the discharge: for an abstract `LiftSys` the conclusion is true as well (a unital
multiplicative additive lift of `ι → ℂ` is `f ↦ Σ_a f(a) P_a` with commuting idempotents `P_a`,
so the Cauchy representation of FC.8(i) holds verbatim); L7 proves it for `Ψ diag Ψ⁻¹`.

## Consequences proved here
* `cdg`, `cdgL`, `nrm_cdg_le`: complex diagonal multipliers and their norm bound;
* `lift_integral_bound`: lifting commutes with `∫₀¹ dt` and a uniform bound passes to the integral;
* `LiftFC.family`: the operator bound for a coefficient function in integral form
  (L7's `IsCoeffFamily`, the output of the Taylor formulas);
* `LiftFC.bound_iv` (FC.8(iv) form): `‖Λ.L s (κ ∘ X)‖ ≤ m₀ + K₁ M γ` if `|κ ∘ X| ≤ m₀`;
* `err_affine`: lift errors of affine combinations of real symbols.

Deviation: `γ ≤ ρ/4` (as in B3 I-FC, `r ≥ 4γ`) instead of L7's `γ ≤ ρ/2`; the interface is weaker
than L7's statement, hence dischargeable from it.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset ComplexConjugate Set

namespace CriticalCounting.Walks.Prop31.Sec8

open Transport

variable {ι : Type} [Fintype ι] {w : ι → ℝ}

/-! ### Complex diagonal multipliers -/

/-- Multiplication by a complex symbol. -/
def cdg (f : ι → ℂ) (u : ι → ℂ) : ι → ℂ := fun x => f x * u x

/-- The complex diagonal multiplier as a linear map. -/
def cdgL (f : ι → ℂ) : Op ι where
  toFun := cdg f
  map_add' u v := by funext x; simp [cdg, mul_add]
  map_smul' a u := by funext x; simp [cdg]; ring

@[simp] lemma cdgL_apply (f : ι → ℂ) (u : ι → ℂ) : cdgL f u = cdg f u := rfl

lemma cdg_cx (k : ι → ℝ) (u : ι → ℂ) : cdg (cx k) u = dg k u := rfl

/-- `‖f u‖ ≤ m ‖u‖` if `|f| ≤ m`. -/
lemma nrm_cdg_le (hw : ∀ x, 0 ≤ w x) {f : ι → ℂ} {m : ℝ} (hm : 0 ≤ m) (hf : ∀ x, ‖f x‖ ≤ m)
    (u : ι → ℂ) : nrm w (cdg f u) ≤ m * nrm w u := by
  have h : nsq w (cdg f u) ≤ m ^ 2 * nsq w u := by
    unfold nsq cdg; rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [norm_mul, mul_pow]
    have : ‖f x‖ ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hf x) 2
    have := mul_le_mul_of_nonneg_right this (sq_nonneg ‖u x‖)
    nlinarith [hw x]
  unfold nrm
  rw [show m * √(nsq w u) = √(m ^ 2 * nsq w u) by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hm]]
  exact Real.sqrt_le_sqrt h

/-! ### The interface -/

/-- **Interface I-FC on a lift system** (cross-lane; consumer form of L7 FC.8(iii)). -/
def LiftFC (Λ : LiftSys ι w) : Prop :=
  ∀ (s : Bool) (N : ℕ) (lo hi : Fin N → ℝ) (ρ γ M : ℝ) (X : Fin N → ι → ℝ)
    (κ : (Fin N → ℂ) → ℂ) (U : Set (Fin N → ℂ)),
    0 < ρ → 0 ≤ γ → γ ≤ ρ / 4 → (∀ l, lo l ≤ hi l) → (∀ l x, X l x ∈ Icc (lo l) (hi l)) →
    (∀ l, OpLe w (Λ.err s (X l)) γ) → IsOpen U → FC.polyRect lo hi ρ ⊆ U →
    DifferentiableOn ℂ κ U → (∀ ζ ∈ FC.polyBdry lo hi ρ, ‖κ ζ‖ ≤ M) →
    OpLe w (Λ.L s (fun x => κ (fun l => (X l x : ℂ)))) (FC.K0 lo hi ρ * M) ∧
    OpLe w (Λ.L s (fun x => κ (fun l => (X l x : ℂ))) -
      cdgL (fun x => κ (fun l => (X l x : ℂ)))) (FC.K1 lo hi ρ * M * γ)

/-! ### Lifting commutes with `∫₀¹` -/

/-- The linear map `f ↦ Λ.L s f u`. -/
def liftAt (Λ : LiftSys ι w) (s : Bool) (u : ι → ℂ) : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) where
  toFun f := Λ.L s f u
  map_add' f g := by rw [Λ.map_add]; rfl
  map_smul' c f := by
    have e : c • f = fun x => c * f x := rfl
    simp only [e, Λ.map_smul_const, LinearMap.smul_apply, RingHom.id_apply]

/-- The linear functional `z ↦ ⟨V, z⟩_w`. -/
def ipL (w : ι → ℝ) (V : ι → ℂ) : (ι → ℂ) →ₗ[ℂ] ℂ where
  toFun := ip w V
  map_add' z z' := ip_add_right w V z z'
  map_smul' a z := by rw [ip_smul_right]; rfl

/-- `‖∫₀¹ v_t dt‖ ≤ K` if `‖v_t‖ ≤ K` on `[0,1]`. -/
lemma nrm_integral_le (hw : ∀ x, 0 ≤ w x) {v : ℝ → ι → ℂ}
    (hv : ContinuousOn v (uIcc 0 1)) {K : ℝ} (hK : ∀ t ∈ Icc (0 : ℝ) 1, nrm w (v t) ≤ K) :
    nrm w (∫ t in (0 : ℝ)..1, v t) ≤ K := by
  set V := ∫ t in (0 : ℝ)..1, v t
  have hK0 : 0 ≤ K := (nrm_nonneg _).trans (hK 0 ⟨le_rfl, zero_le_one⟩)
  have hvi : IntervalIntegrable v MeasureTheory.volume 0 1 := hv.intervalIntegrable
  set φ := LinearMap.toContinuousLinearMap (ipL w V)
  have hφ : φ V = ∫ t in (0 : ℝ)..1, φ (v t) := (φ.intervalIntegral_comp_comm hvi).symm
  have hb : ‖φ V‖ ≤ nrm w V * K := by
    rw [hφ]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := nrm w V * K) (f := fun t => φ (v t)) (fun t ht => by
        have ht' : t ∈ Icc (0 : ℝ) 1 := by
          rw [uIoc_of_le zero_le_one] at ht; exact ⟨ht.1.le, ht.2⟩
        change ‖ip w V (v t)‖ ≤ _
        exact (norm_ip_le hw _ _).trans (mul_le_mul_of_nonneg_left (hK t ht') (nrm_nonneg _)))
    simpa using this
  have hVV : φ V = (nsq w V : ℂ) := ip_self w V
  rw [hVV, Complex.norm_real, Real.norm_of_nonneg (nsq_nonneg hw V), ← nrm_sq hw, sq] at hb
  by_cases h0 : nrm w V = 0
  · rw [h0]; exact hK0
  · have hpos : 0 < nrm w V := lt_of_le_of_ne (nrm_nonneg _) (Ne.symm h0)
    exact le_of_mul_le_mul_left hb hpos

/-- **Lifting commutes with `∫₀¹ dt`**, and a uniform bound passes to the integral. -/
lemma lift_integral_bound (hw : ∀ x, 0 ≤ w x) (Λ : LiftSys ι w) (s : Bool) (g : ℝ → ι → ℂ)
    (hg : ∀ x, ContinuousOn (fun t => g t x) (Icc 0 1)) (u : ι → ℂ) {K : ℝ}
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, nrm w (Λ.L s (g t) u) ≤ K) :
    nrm w (Λ.L s (fun x => ∫ t in (0 : ℝ)..1, g t x) u) ≤ K := by
  have hgc : ContinuousOn g (uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]; exact continuousOn_pi.mpr hg
  have hgi : IntervalIntegrable g MeasureTheory.volume 0 1 := hgc.intervalIntegrable
  have hpt : (fun x => ∫ t in (0 : ℝ)..1, g t x) = ∫ t in (0 : ℝ)..1, g t := by
    funext x
    have := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) x).intervalIntegral_comp_comm
      hgi
    simpa using this
  set F := LinearMap.toContinuousLinearMap (liftAt Λ s u)
  have hF : ∀ f, F f = Λ.L s f u := fun _ => rfl
  have hint : Λ.L s (∫ t in (0 : ℝ)..1, g t) u = ∫ t in (0 : ℝ)..1, Λ.L s (g t) u := by
    rw [← hF, ← F.intervalIntegral_comp_comm hgi]
    rfl
  rw [hpt, hint]
  exact nrm_integral_le hw ((F.continuous.comp_continuousOn hgc).congr fun t _ => (hF _).symm) hK

/-- A real point of the box lies in every polyrectangle. -/
lemma real_mem_polyRect {N : ℕ} {lo hi : Fin N → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) {z : Fin N → ℝ}
    (hz : ∀ l, z l ∈ Icc (lo l) (hi l)) : (fun l => (z l : ℂ)) ∈ FC.polyRect lo hi ρ := by
  intro l
  simp only [Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨⟨by linarith [(hz l).1], by linarith [(hz l).2]⟩, ⟨by linarith, hρ⟩⟩

/-- **FC for coefficient functions in integral form** (`IsCoeffFamily`, L7). -/
theorem LiftFC.family (hw : ∀ x, 0 ≤ w x) {Λ : LiftSys ι w} (hFC : LiftFC Λ) (s : Bool) {N : ℕ}
    {lo hi : Fin N → ℝ} {ρ γ M : ℝ} (hρ : 0 < ρ) (hγ0 : 0 ≤ γ) (hγ : γ ≤ ρ / 4)
    (hlh : ∀ l, lo l ≤ hi l) (X : Fin N → ι → ℝ) (hX : ∀ l x, X l x ∈ Icc (lo l) (hi l))
    (herr : ∀ l, OpLe w (Λ.err s (X l)) γ) {G : ℝ → (Fin N → ℂ) → ℂ}
    (hG : FC.IsCoeffFamily lo hi ρ G M) :
    OpLe w (Λ.L s (fun x => ∫ t in (0 : ℝ)..1, G t (fun l => (X l x : ℂ))))
      (FC.K0 lo hi ρ * M) := by
  intro u
  refine lift_integral_bound hw Λ s (fun t x => G t (fun l => (X l x : ℂ)))
    (fun x => hG.2.2 _ (real_mem_polyRect hρ.le fun l => hX l x)) u fun t ht => ?_
  obtain ⟨U, hU, hRU, hd⟩ := hG.1 t ht
  exact (hFC s N lo hi ρ γ M X (G t) U hρ hγ0 hγ hlh hX herr hU hRU hd (hG.2.1 t ht)).1 u

/-- **FC.8(iv) form**: `‖Λ.L s (κ ∘ X)‖ ≤ m₀ + K₁ M γ` if `|κ ∘ X| ≤ m₀` at the real points. -/
theorem LiftFC.bound_iv (hw : ∀ x, 0 ≤ w x) {Λ : LiftSys ι w} (hFC : LiftFC Λ) (s : Bool)
    {N : ℕ} {lo hi : Fin N → ℝ} {ρ γ M : ℝ} (hρ : 0 < ρ) (hγ0 : 0 ≤ γ) (hγ : γ ≤ ρ / 4)
    (hlh : ∀ l, lo l ≤ hi l) (X : Fin N → ι → ℝ) (hX : ∀ l x, X l x ∈ Icc (lo l) (hi l))
    (herr : ∀ l, OpLe w (Λ.err s (X l)) γ) {κ : (Fin N → ℂ) → ℂ} {U : Set (Fin N → ℂ)}
    (hU : IsOpen U) (hRU : FC.polyRect lo hi ρ ⊆ U) (hκ : DifferentiableOn ℂ κ U)
    (hM : ∀ ζ ∈ FC.polyBdry lo hi ρ, ‖κ ζ‖ ≤ M) {m₀ : ℝ} (hm₀ : 0 ≤ m₀)
    (hκz : ∀ x, ‖κ (fun l => (X l x : ℂ))‖ ≤ m₀) :
    OpLe w (Λ.L s (fun x => κ (fun l => (X l x : ℂ)))) (m₀ + FC.K1 lo hi ρ * M * γ) := by
  intro u
  have h2 := (hFC s N lo hi ρ γ M X κ U hρ hγ0 hγ hlh hX herr hU hRU hκ hM).2 u
  have h1 := nrm_cdg_le hw hm₀ hκz u
  have e : Λ.L s (fun x => κ (fun l => (X l x : ℂ))) u =
      cdg (fun x => κ (fun l => (X l x : ℂ))) u +
        (Λ.L s (fun x => κ (fun l => (X l x : ℂ))) - cdgL (fun x => κ (fun l => (X l x : ℂ)))) u := by
    simp
  rw [e]
  refine (nrm_add_le hw _ _).trans ?_
  nlinarith

/-! ### Lift errors of affine combinations -/

lemma cx_affine (a b c : ℝ) (k1 k2 : ι → ℝ) :
    cx (fun x => a * k1 x + b * k2 x + c) =
      (fun x => (a : ℂ) * cx k1 x) + (fun x => (b : ℂ) * cx k2 x) + (fun _ => (c : ℂ)) := by
  funext x; simp [cx]

/-- `err(a k₁ + b k₂ + c) = a err k₁ + b err k₂`. -/
lemma err_affine (Λ : LiftSys ι w) (s : Bool) (a b c : ℝ) (k1 k2 : ι → ℝ) (u : ι → ℂ) :
    Λ.err s (fun x => a * k1 x + b * k2 x + c) u =
      (a : ℂ) • Λ.err s k1 u + (b : ℂ) • Λ.err s k2 u := by
  simp only [LiftSys.err, LiftSys.Lr, LinearMap.sub_apply, dgL_apply]
  rw [cx_affine, Λ.map_add, Λ.map_add, Λ.map_smul_const, Λ.map_smul_const, Λ.map_const]
  funext x
  simp [dg]
  ring

/-- `‖err(a k₁ + b k₂ + c) u‖ ≤ |a| ‖err k₁ u‖ + |b| ‖err k₂ u‖`. -/
lemma nrm_err_affine_le (hw : ∀ x, 0 ≤ w x) (Λ : LiftSys ι w) (s : Bool) (a b c : ℝ)
    (k1 k2 : ι → ℝ) (u : ι → ℂ) :
    nrm w (Λ.err s (fun x => a * k1 x + b * k2 x + c) u) ≤
      |a| * nrm w (Λ.err s k1 u) + |b| * nrm w (Λ.err s k2 u) := by
  rw [err_affine]
  refine (nrm_add_le hw _ _).trans ?_
  rw [nrm_smul, nrm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]

end CriticalCounting.Walks.Prop31.Sec8
