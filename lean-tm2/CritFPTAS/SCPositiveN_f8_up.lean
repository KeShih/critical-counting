import CritFPTAS.SCPositiveSplit

/-!
# SC-POSITIVE node `[F8-UP]` (sorry-free)

Design report: `formalization/reports/SCPOSITIVE-design.md` §14 (node table, prover hints) and §16
(round-1 prover result). Proves `f8_up_proof : PosF8UpStmt` (frozen in `SCPositiveSplit.lean`).
No `may_assume`. AI work, not human-reviewed.

Source (positive.md §4): "Bound each square by `Cu_a^{-2}exp(u_a|X_{i_a}|)`. Summing over signs and
applying (F7) gives an upper bound `e^{CΘ+Ck}Π_au_a^{-2}`, since collecting repeated indices can only
decrease the absolute quadratic estimate relative to all positive signs."

Proof.
1. Pointwise, for `u > 0`: `x² ≤ 2u^{-2}(e^{ux} + e^{-ux})` (`t = u|x|`, `t² ≤ 2e^t` from
   `Real.quadratic_le_exp_of_nonneg`, and `e^{u|x|} ≤ e^{ux} + e^{-ux}` by `Real.exp_abs_le`).
2. Product over the tuple and expansion over sign vectors `ε : Fin k → Bool`:
   `Π_a(e^{y_a}+e^{-y_a}) = Σ_ε exp(Σ_a ε_a y_a)` (`Fintype.prod_sum`, `Real.exp_sum`).
3. Collecting repeated indices: `Σ_a ε_a u_a X_{I a} = Σ_i s_ε(i) X_i` with
   `s_ε(i) = Σ_{a : I a = i} ε_a u_a` (`grpF8Up`, `sum_grp_mul_f8up`).
4. The MGF hypothesis at `s_ε`, with `|s_ε(i)| ≤ t(i) = Σ_{a : I a = i} u_a` and `J ≥ 0`:
   `Σ_{ij}|s_ε(i)|J_{ij}|s_ε(j)| ≤ Σ_{ij} t(i)J_{ij}t(j) = Σ_{a,b}u_aJ_{I a,I b}u_b = k` by the barrier
   equations `u_a Σ_b J_{I a, I b} u_b = 1`.
5. `2^k` sign vectors, `2^k` from step 1: the constant is `C = C₀ + log 4`.

(The design hint used `t²/4 ≤ e^{t−2}` and `C = C₀ + log 8 − 2`; the quadratic Taylor bound gives
the slightly different, equally admissible `C = C₀ + log 4`. The hypothesis `Σμ = 1` is not needed:
the case `E e^{⟨s,X⟩} ≤ 0` is handled directly.)

Reused (Mathlib): `Real.quadratic_le_exp_of_nonneg`, `Real.exp_abs_le`, `Fintype.prod_sum`,
`Real.exp_sum`, `Real.exp_log`, `Real.exp_nat_mul`, `Finset.prod_le_prod₀`,
`Finset.prod_mul_distrib`, `Finset.abs_sum_le_sum_abs`, `Finset.sum_ite_eq`, `Finset.sum_comm`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCPositive

open Finset

/-- The sign `±1` of a Boolean (`true ↦ 1`, `false ↦ −1`). -/
def sgnF8Up (b : Bool) : ℝ := if b then 1 else -1

lemma abs_sgnF8Up (b : Bool) : |sgnF8Up b| = 1 := by
  cases b <;> simp [sgnF8Up]

/-- Pointwise square bound: `x² ≤ 2u^{-2}(e^{ux} + e^{-ux})` for `u > 0`. -/
lemma sq_le_exp_f8up (x u : ℝ) (hu : 0 < u) :
    x ^ 2 ≤ 2 * (u ^ 2)⁻¹ * (Real.exp (u * x) + Real.exp (-(u * x))) := by
  have ht : 0 ≤ u * |x| := by positivity
  have h1 := Real.quadratic_le_exp_of_nonneg ht
  have h2 : Real.exp (u * |x|) ≤ Real.exp (u * x) + Real.exp (-(u * x)) := by
    have e := Real.exp_abs_le (u * x)
    rwa [abs_mul, abs_of_pos hu] at e
  have h3 : (u * |x|) ^ 2 = u ^ 2 * x ^ 2 := by rw [mul_pow, sq_abs]
  have hu2 : 0 < u ^ 2 := by positivity
  have h4 : u ^ 2 * x ^ 2 ≤ 2 * (Real.exp (u * x) + Real.exp (-(u * x))) := by
    rw [← h3]; linarith
  calc x ^ 2 = (u ^ 2)⁻¹ * (u ^ 2 * x ^ 2) := by
        rw [← mul_assoc, inv_mul_cancel₀ hu2.ne', one_mul]
    _ ≤ (u ^ 2)⁻¹ * (2 * (Real.exp (u * x) + Real.exp (-(u * x)))) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = 2 * (u ^ 2)⁻¹ * (Real.exp (u * x) + Real.exp (-(u * x))) := by ring

/-- Expansion over sign vectors: `Π_a (e^{y_a} + e^{-y_a}) = Σ_ε exp(Σ_a ε_a y_a)`. -/
lemma prod_cosh_expand_f8up {k : ℕ} (y : Fin k → ℝ) :
    ∏ a, (Real.exp (y a) + Real.exp (-(y a))) =
      ∑ ε : Fin k → Bool, Real.exp (∑ a, sgnF8Up (ε a) * y a) := by
  have h : ∀ a, Real.exp (y a) + Real.exp (-(y a)) = ∑ b : Bool, Real.exp (sgnF8Up b * y a) := by
    intro a; simp [sgnF8Up]
  rw [Finset.prod_congr rfl (fun a _ => h a), Fintype.prod_sum]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [Real.exp_sum]

/-- Collecting a tuple of coefficients by index: `grpF8Up I w i = Σ_{a : I a = i} w_a`. -/
def grpF8Up {ι : Type} {k : ℕ} [DecidableEq ι] (I : Fin k → ι) (w : Fin k → ℝ) (i : ι) : ℝ :=
  ∑ a, if I a = i then w a else 0

/-- `Σ_i (Σ_{a : I a = i} w_a) f_i = Σ_a w_a f_{I a}`. -/
lemma sum_grp_mul_f8up {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (I : Fin k → ι)
    (w : Fin k → ℝ) (f : ι → ℝ) :
    ∑ i, grpF8Up I w i * f i = ∑ a, w a * f (I a) := by
  simp only [grpF8Up, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_ite_eq]
  simp

/-- **[F8-UP]** (positive.md §4: "Bound each square by `Cu_a^{-2}exp(u_a|X_{i_a}|)`. Summing over
signs and applying (F7) gives an upper bound `e^{CΘ+Ck}Π_au_a^{-2}`, since collecting repeated
indices can only decrease the absolute quadratic estimate relative to all positive signs.").
Constant `C = C₀ + log 4`. -/
theorem f8_up_proof : PosF8UpStmt := by
  intro C₀ hC₀
  refine ⟨C₀ + Real.log 4, by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num); linarith, ?_⟩
  intro Ω _ μ hμ hμ1 ι _ _ X J hJ A hA hmgf k I u hu hbar
  -- the positive-sign grouping `t = grpF8Up I u`
  have ht0 : ∀ i, 0 ≤ grpF8Up I u i := fun i =>
    Finset.sum_nonneg fun a _ => by
      split_ifs
      · exact (hu a).le
      · exact le_rfl
  -- `tᵀ J t = Σ_{a,b} u_a J_{I a, I b} u_b = k`
  have hQt : ∑ i, ∑ j, grpF8Up I u i * J i j * grpF8Up I u j = k := by
    have e1 : ∀ i, ∑ j, grpF8Up I u i * J i j * grpF8Up I u j =
        grpF8Up I u i * ∑ b, u b * J i (I b) := by
      intro i
      have e := sum_grp_mul_f8up I u (fun j => J i j)
      beta_reduce at e
      rw [← e, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [Finset.sum_congr rfl fun i _ => e1 i]
    have e2 := sum_grp_mul_f8up I u (fun i => ∑ b, u b * J i (I b))
    beta_reduce at e2
    rw [e2]
    calc ∑ a, u a * ∑ b, u b * J (I a) (I b) = ∑ _a : Fin k, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← hbar a]
          congr 1
          refine Finset.sum_congr rfl fun b _ => ?_
          ring
      _ = k := by simp
  -- the absolute quadratic estimate at every sign vector is at most `k`
  have hQ : ∀ ε : Fin k → Bool,
      ∑ i, ∑ j, |grpF8Up I (fun a => sgnF8Up (ε a) * u a) i| * J i j *
        |grpF8Up I (fun a => sgnF8Up (ε a) * u a) j| ≤ k := by
    intro ε
    have habs : ∀ i, |grpF8Up I (fun a => sgnF8Up (ε a) * u a) i| ≤ grpF8Up I u i := by
      intro i
      unfold grpF8Up
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      split_ifs
      · rw [abs_mul, abs_sgnF8Up, one_mul, abs_of_pos (hu a)]
      · simp
    rw [← hQt]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_right (habs i) (hJ i j)) (habs j) (abs_nonneg _)
      (mul_nonneg (ht0 i) (hJ i j))
  -- the MGF bound at every sign vector
  have hM : ∀ ε : Fin k → Bool,
      ∑ ω, μ ω * Real.exp (∑ a, sgnF8Up (ε a) * (u a * X ω (I a))) ≤ Real.exp (A + C₀ * k) := by
    intro ε
    have hlin : ∀ ω, ∑ a, sgnF8Up (ε a) * (u a * X ω (I a)) =
        ∑ i, grpF8Up I (fun a => sgnF8Up (ε a) * u a) i * X ω i := by
      intro ω
      have e := sum_grp_mul_f8up I (fun a => sgnF8Up (ε a) * u a) (X ω)
      beta_reduce at e
      rw [e]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    rw [Finset.sum_congr rfl fun ω _ => by rw [hlin ω]]
    have hle : Real.log (∑ ω, μ ω * Real.exp
        (∑ i, grpF8Up I (fun a => sgnF8Up (ε a) * u a) i * X ω i)) ≤ A + C₀ * k := by
      refine (hmgf _).trans ?_
      have := mul_le_mul_of_nonneg_left (hQ ε) hC₀
      linarith
    rcases le_or_gt (∑ ω, μ ω * Real.exp
        (∑ i, grpF8Up I (fun a => sgnF8Up (ε a) * u a) i * X ω i)) 0 with h | h
    · exact h.trans (Real.exp_pos _).le
    · rw [← Real.exp_log h]
      exact Real.exp_le_exp.mpr hle
  -- pointwise product bound
  have hprod : ∀ ω, ∏ a, X ω (I a) ^ 2 ≤ (∏ a, (2 * (u a ^ 2)⁻¹)) *
      ∑ ε : Fin k → Bool, Real.exp (∑ a, sgnF8Up (ε a) * (u a * X ω (I a))) := by
    intro ω
    calc ∏ a, X ω (I a) ^ 2
        ≤ ∏ a, (2 * (u a ^ 2)⁻¹ *
            (Real.exp (u a * X ω (I a)) + Real.exp (-(u a * X ω (I a))))) :=
          Finset.prod_le_prod₀ (fun a _ => sq_nonneg _) (fun a _ => sq_le_exp_f8up _ _ (hu a))
      _ = (∏ a, (2 * (u a ^ 2)⁻¹)) *
            ∏ a, (Real.exp (u a * X ω (I a)) + Real.exp (-(u a * X ω (I a)))) :=
          Finset.prod_mul_distrib
      _ = _ := by
          congr 1
          exact prod_cosh_expand_f8up (fun a => u a * X ω (I a))
  have hK : 0 ≤ ∏ a, (2 * (u a ^ 2)⁻¹) :=
    Finset.prod_nonneg fun a _ => by have := hu a; positivity
  calc ∑ ω, μ ω * ∏ a, X ω (I a) ^ 2
      ≤ ∑ ω, μ ω * ((∏ a, (2 * (u a ^ 2)⁻¹)) *
          ∑ ε : Fin k → Bool, Real.exp (∑ a, sgnF8Up (ε a) * (u a * X ω (I a)))) :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hprod ω) (hμ ω)
    _ = ∑ ε : Fin k → Bool, (∏ a, (2 * (u a ^ 2)⁻¹)) *
          ∑ ω, μ ω * Real.exp (∑ a, sgnF8Up (ε a) * (u a * X ω (I a))) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ε _ => Finset.sum_congr rfl fun ω _ => ?_
        ring
    _ ≤ ∑ _ε : Fin k → Bool, (∏ a, (2 * (u a ^ 2)⁻¹)) * Real.exp (A + C₀ * k) :=
        Finset.sum_le_sum fun ε _ => mul_le_mul_of_nonneg_left (hM ε) hK
    _ = Real.exp (A + (C₀ + Real.log 4) * k) * ∏ a, (u a ^ 2)⁻¹ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
        have e4 : Real.exp (A + (C₀ + Real.log 4) * k) = Real.exp (A + C₀ * k) * (4 : ℝ) ^ k := by
          rw [show A + (C₀ + Real.log 4) * k = (A + C₀ * k) + k * Real.log 4 by ring,
            Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num)]
        rw [e4, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
        push_cast
        ring

end CritFPTAS.SCPositive
