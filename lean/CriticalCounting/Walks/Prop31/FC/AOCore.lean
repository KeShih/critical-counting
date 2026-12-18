import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# FC/AOCore: the operator algebra of the analytic observation (S7.2, abstract part)

Lane L7 of the Prop 3.1 campaign. Blueprint B2 §6, S7.2 (proof). Paper (`critical-counting-walks.tex`),
§7, "Checking the perturbation bounds":

> Here is the local analytic observation used throughout. Suppose each entry of a row is analytic
> on a tube … Replace the inputs by commuting operators differing by at most `γ` … Then the new row
> minus the original satisfies (eq:pert) … Write each lifted entry as a constant plus a sum of
> analytic coefficient functions times offsets … reverse the factor order within each commuting
> tuple … leaving an offset or error at each end and using the adjoint on the left.

This file isolates the purely algebraic part of the proof, on an arbitrary complex Hilbert space.
Data: offsets `X_j` (in the application diagonal, `ξ_j(Z)`), lifted offsets `X̃_j = X_j + E_j`,
lifted / original coefficient operators. Hypotheses are exactly the norm facts the functional
calculus (FC.8) and the hypotheses (A3)–(A4) provide:

* `‖X_j u‖, ‖X_j† u‖ ≤ β b(u)` (offsets controlled by `B`, `β = c_B⁻¹`, `b(u) = ‖B u‖`),
* `‖E_j u‖, ‖E_j† u‖ ≤ D(u)` (offset errors inside `D`),
* `‖C̃‖ ≤ a₀`, `‖C̃ − C‖ ≤ a₁ γ` (FC.8), and for the linear coefficients of the mean
  `‖c̃‖ ≤ b₀ l`, `‖c̃ − c‖ ≤ b₁ l γ` together with `l ‖u‖ ≤ β b(u)`.

Results:
* `core_row`: for `A = (κ⁰ + Σ_j C̃_j X̃_j) − (κ⁰ + Σ_j C_j X_j)` with `C̃_j X̃_j = X̃_j C̃_j`,
  `C_j X_j = X_j C_j`: `‖A u‖ + ‖A† u‖ ≤ 2 n (a₀ D(u) + a₁ β γ b(u))` (first half of (eq:pert)).
* `core_mean`: for `Ā = (κ̄⁰ + Σ_j c̃_j X̃_j + Σ_{j,k} X̃_j C̃_{jk} X̃_k) − (same without tildes)`:
  `|⟪v, Ā u⟫| ≤ (n+1)² (b₀ + b₁ + a₀ + a₁)(1 + β)² (D(v)D(u) + b(v)D(u) + D(v)b(u) + γ b(v)b(u))`
  (second half of (eq:pert)).

## Deviations

* `D` is any function with `‖E_j u‖ ≤ D(u)` and `‖E_j† u‖ ≤ D(u)` for every `j` (weaker than B2's
  root-sum-of-squares requirement, which implies it); consequently the constants carry factors
  `n`, `(n+1)²` (`n` = number of offsets) instead of `√n`, `n`. All constants are explicit.
-/

noncomputable section

namespace CriticalCounting.Walks.Prop31.FC

open ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

local notation "adj" => ContinuousLinearMap.adjoint

lemma adjoint_mul' (A B : E →L[ℂ] E) : (adj (A * B)) = (adj B) * (adj A) := adjoint_comp A B

lemma norm_adjoint_eq (A : E →L[ℂ] E) : ‖(adj A)‖ = ‖A‖ := LinearIsometryEquiv.norm_map _ A

omit [CompleteSpace E] in
lemma norm_apply_le_of {T : E →L[ℂ] E} {c : ℝ} (hT : ‖T‖ ≤ c) (u : E) : ‖T u‖ ≤ c * ‖u‖ :=
  (T.le_opNorm u).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg u))

/-- **S7.2, row part (abstract).** -/
theorem core_row {n : ℕ} (Xt X E' Ct C : Fin n → (E →L[ℂ] E)) (κ0 : ℂ)
    (hXt : ∀ j, Xt j = X j + E' j) (hcommt : ∀ j, Ct j * Xt j = Xt j * Ct j)
    (hcomm : ∀ j, C j * X j = X j * C j)
    {a0 a1 β γ : ℝ} (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (hγ : 0 ≤ γ)
    (hCt : ∀ j, ‖Ct j‖ ≤ a0) (hCd : ∀ j, ‖Ct j - C j‖ ≤ a1 * γ)
    (b D : E → ℝ) (hX : ∀ j u, ‖X j u‖ ≤ β * b u ∧ ‖(adj (X j)) u‖ ≤ β * b u)
    (hE : ∀ j u, ‖E' j u‖ ≤ D u ∧ ‖(adj (E' j)) u‖ ≤ D u) (u : E) :
    ‖((κ0 • (1 : E →L[ℂ] E) + ∑ j, Ct j * Xt j) - (κ0 • 1 + ∑ j, C j * X j)) u‖ +
      ‖(adj ((κ0 • (1 : E →L[ℂ] E) + ∑ j, Ct j * Xt j) - (κ0 • 1 + ∑ j, C j * X j))) u‖
      ≤ 2 * n * (a0 * D u + a1 * β * γ * b u) := by
  have hA : (κ0 • (1 : E →L[ℂ] E) + ∑ j, Ct j * Xt j) - (κ0 • 1 + ∑ j, C j * X j) =
      ∑ j, (Ct j * Xt j - C j * X j) := by
    rw [add_sub_add_left_eq_sub, Finset.sum_sub_distrib]
  -- first form: `C̃ E + (C̃ − C) X`
  have h1 : ∀ j, Ct j * Xt j - C j * X j = Ct j * E' j + (Ct j - C j) * X j := by
    intro j; rw [hXt j, mul_add, sub_mul]; abel
  -- second form: `E C̃ + X (C̃ − C)` (reverse the factor order within each commuting pair)
  have h2 : ∀ j, Ct j * Xt j - C j * X j = E' j * Ct j + X j * (Ct j - C j) := by
    intro j; rw [hcommt j, hcomm j, hXt j, add_mul, mul_sub]; abel
  have hterm : ∀ j, a0 * ‖E' j u‖ + a1 * γ * ‖X j u‖ ≤ a0 * D u + a1 * β * γ * b u := by
    intro j
    have := (hX j u).1; have := (hE j u).1
    have : a1 * γ * ‖X j u‖ ≤ a1 * γ * (β * b u) := by gcongr
    nlinarith
  have hterm' : ∀ j, a0 * ‖(adj (E' j)) u‖ + a1 * γ * ‖(adj (X j)) u‖ ≤ a0 * D u + a1 * β * γ * b u := by
    intro j
    have := (hX j u).2; have := (hE j u).2
    have : a1 * γ * ‖(adj (X j)) u‖ ≤ a1 * γ * (β * b u) := by gcongr
    nlinarith
  have hn1 : ‖(∑ j, (Ct j * Xt j - C j * X j)) u‖ ≤ n * (a0 * D u + a1 * β * γ * b u) := by
    rw [sum_apply]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j, ‖(Ct j * Xt j - C j * X j) u‖
        ≤ ∑ _j : Fin n, (a0 * D u + a1 * β * γ * b u) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [h1 j]
          refine le_trans ?_ (hterm j)
          rw [add_apply, mul_apply_eq_comp, mul_apply_eq_comp]
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · exact norm_apply_le_of (hCt j) _
          · exact norm_apply_le_of (hCd j) _
      _ = n * (a0 * D u + a1 * β * γ * b u) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn2 : ‖(adj (∑ j, (Ct j * Xt j - C j * X j))) u‖ ≤ n * (a0 * D u + a1 * β * γ * b u) := by
    rw [map_sum, sum_apply]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j, ‖(adj (Ct j * Xt j - C j * X j)) u‖
        ≤ ∑ _j : Fin n, (a0 * D u + a1 * β * γ * b u) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [h2 j, map_add, adjoint_mul', adjoint_mul']
          refine le_trans ?_ (hterm' j)
          rw [add_apply, mul_apply_eq_comp, mul_apply_eq_comp]
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · exact norm_apply_le_of ((norm_adjoint_eq _).trans_le (hCt j)) _
          · exact norm_apply_le_of ((norm_adjoint_eq _).trans_le (hCd j)) _
      _ = n * (a0 * D u + a1 * β * γ * b u) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hA]
  linarith

/-- `x ≤ (1+β)² x`, `β x ≤ (1+β)² x`, `β² x ≤ (1+β)² x` for `x, β ≥ 0`. -/
lemma le_one_add_sq_mul {β x : ℝ} (hβ : 0 ≤ β) (hx : 0 ≤ x) :
    x ≤ (1 + β) ^ 2 * x ∧ β * x ≤ (1 + β) ^ 2 * x ∧ β ^ 2 * x ≤ (1 + β) ^ 2 * x := by
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [mul_nonneg hβ hx, mul_nonneg (mul_nonneg hβ hβ) hx]

/-- **S7.2, mean part (abstract).** -/
theorem core_mean {n : ℕ} (Xt X E' ct c : Fin n → (E →L[ℂ] E)) (Ct C : Fin n → Fin n → (E →L[ℂ] E))
    (κ0 : ℂ) (hXt : ∀ j, Xt j = X j + E' j)
    {a0 a1 b0 b1 β γ l : ℝ} (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hl0 : 0 ≤ l)
    (hct : ∀ j, ‖ct j‖ ≤ b0 * l) (hcd : ∀ j, ‖ct j - c j‖ ≤ b1 * l * γ)
    (hCt : ∀ j k, ‖Ct j k‖ ≤ a0) (hCd : ∀ j k, ‖Ct j k - C j k‖ ≤ a1 * γ)
    (b D : E → ℝ) (hb : ∀ u, 0 ≤ b u) (hD : ∀ u, 0 ≤ D u)
    (hX : ∀ j u, ‖X j u‖ ≤ β * b u ∧ ‖(adj (X j)) u‖ ≤ β * b u)
    (hE : ∀ j u, ‖E' j u‖ ≤ D u ∧ ‖(adj (E' j)) u‖ ≤ D u)
    (hl : ∀ u, l * ‖u‖ ≤ β * b u) (u v : E) :
    ‖inner ℂ v (((κ0 • (1 : E →L[ℂ] E) + ∑ j, ct j * Xt j + ∑ j, ∑ k, Xt j * Ct j k * Xt k) -
        (κ0 • 1 + ∑ j, c j * X j + ∑ j, ∑ k, X j * C j k * X k)) u)‖
      ≤ (n + 1) ^ 2 * (b0 + b1 + a0 + a1) * (1 + β) ^ 2 *
          (D v * D u + b v * D u + D v * b u + γ * b v * b u) := by
  set P := D v * D u + b v * D u + D v * b u + γ * b v * b u with hP
  have hbu := hb u; have hbv := hb v; have hDu := hD u; have hDv := hD v
  have hP0 : 0 ≤ P := by positivity
  have hA : ((κ0 • (1 : E →L[ℂ] E) + ∑ j, ct j * Xt j + ∑ j, ∑ k, Xt j * Ct j k * Xt k) -
        (κ0 • 1 + ∑ j, c j * X j + ∑ j, ∑ k, X j * C j k * X k)) =
      ∑ j, (ct j * E' j + (ct j - c j) * X j) +
        ∑ j, ∑ k, (E' j * Ct j k * Xt k + X j * Ct j k * E' k + X j * (Ct j k - C j k) * X k) := by
    have e1 : ∀ j, ct j * Xt j - c j * X j = ct j * E' j + (ct j - c j) * X j := by
      intro j; rw [hXt j, mul_add, sub_mul]; abel
    have e2 : ∀ j k, Xt j * Ct j k * Xt k - X j * C j k * X k =
        E' j * Ct j k * Xt k + X j * Ct j k * E' k + X j * (Ct j k - C j k) * X k := by
      intro j k
      rw [hXt j, hXt k]
      simp only [add_mul, mul_add, mul_sub, sub_mul]
      abel
    simp_rw [← e1, ← e2, Finset.sum_sub_distrib]
    abel
  -- linear terms
  have hlin : ∀ j, ‖inner ℂ v ((ct j * E' j + (ct j - c j) * X j) u)‖ ≤
      (b0 + b1) * (1 + β) ^ 2 * P := by
    intro j
    have hlv := hl v
    have t1 : ‖inner ℂ v ((ct j * E' j) u)‖ ≤ b0 * β * (b v * D u) := by
      rw [mul_apply_eq_comp]
      calc _ ≤ ‖v‖ * ‖ct j (E' j u)‖ := norm_inner_le_norm _ _
        _ ≤ ‖v‖ * (b0 * l * D u) := by
            gcongr
            exact (norm_apply_le_of (hct j) _).trans (by gcongr; exact (hE j u).1)
        _ = b0 * (l * ‖v‖) * D u := by ring
        _ ≤ b0 * (β * b v) * D u := by gcongr
        _ = _ := by ring
    have t2 : ‖inner ℂ v (((ct j - c j) * X j) u)‖ ≤ b1 * β ^ 2 * (γ * b v * b u) := by
      rw [mul_apply_eq_comp]
      calc _ ≤ ‖v‖ * ‖(ct j - c j) (X j u)‖ := norm_inner_le_norm _ _
        _ ≤ ‖v‖ * (b1 * l * γ * (β * b u)) := by
            gcongr
            exact (norm_apply_le_of (hcd j) _).trans (by gcongr; exact (hX j u).1)
        _ = b1 * γ * β * (l * ‖v‖) * b u := by ring
        _ ≤ b1 * γ * β * (β * b v) * b u := by gcongr
        _ = _ := by ring
    rw [add_apply, inner_add_right]
    refine (norm_add_le _ _).trans ((add_le_add t1 t2).trans ?_)
    obtain ⟨-, k1, -⟩ := le_one_add_sq_mul hβ (show 0 ≤ b v * D u by positivity)
    obtain ⟨-, -, k2⟩ := le_one_add_sq_mul hβ (show 0 ≤ γ * b v * b u by positivity)
    have hP1 : b v * D u ≤ P := by
      rw [hP]
      nlinarith [mul_nonneg hDv hDu, mul_nonneg hDv hbu, mul_nonneg (mul_nonneg hγ hbv) hbu]
    have hP2 : γ * b v * b u ≤ P := by
      rw [hP]
      nlinarith [mul_nonneg hDv hDu, mul_nonneg hDv hbu, mul_nonneg hbv hDu]
    calc b0 * β * (b v * D u) + b1 * β ^ 2 * (γ * b v * b u)
        = b0 * (β * (b v * D u)) + b1 * (β ^ 2 * (γ * b v * b u)) := by ring
      _ ≤ b0 * ((1 + β) ^ 2 * (b v * D u)) + b1 * ((1 + β) ^ 2 * (γ * b v * b u)) := by
          gcongr
      _ ≤ b0 * ((1 + β) ^ 2 * P) + b1 * ((1 + β) ^ 2 * P) := by gcongr
      _ = (b0 + b1) * (1 + β) ^ 2 * P := by ring
  -- quadratic terms
  have hquad : ∀ j k, ‖inner ℂ v ((E' j * Ct j k * Xt k + X j * Ct j k * E' k +
      X j * (Ct j k - C j k) * X k) u)‖ ≤ (a0 + a1) * (1 + β) ^ 2 * P := by
    intro j k
    have hXtk : ‖Xt k u‖ ≤ β * b u + D u := by
      rw [hXt k, add_apply]; exact (norm_add_le _ _).trans (add_le_add (hX k u).1 (hE k u).1)
    have t1 : ‖inner ℂ v ((E' j * Ct j k * Xt k) u)‖ ≤ a0 * (β * (D v * b u) + D v * D u) := by
      rw [mul_apply_eq_comp, mul_apply_eq_comp, ← adjoint_inner_left]
      calc _ ≤ ‖(adj (E' j)) v‖ * ‖Ct j k (Xt k u)‖ := norm_inner_le_norm _ _
        _ ≤ D v * (a0 * (β * b u + D u)) := by
            gcongr
            · exact (hE j v).2
            · exact (norm_apply_le_of (hCt j k) _).trans (by gcongr)
        _ = _ := by ring
    have t2 : ‖inner ℂ v ((X j * Ct j k * E' k) u)‖ ≤ a0 * (β * (b v * D u)) := by
      rw [mul_apply_eq_comp, mul_apply_eq_comp, ← adjoint_inner_left]
      calc _ ≤ ‖(adj (X j)) v‖ * ‖Ct j k (E' k u)‖ := norm_inner_le_norm _ _
        _ ≤ (β * b v) * (a0 * D u) := by
            gcongr
            · exact (hX j v).2
            · exact (norm_apply_le_of (hCt j k) _).trans (by gcongr; exact (hE k u).1)
        _ = _ := by ring
    have t3 : ‖inner ℂ v ((X j * (Ct j k - C j k) * X k) u)‖ ≤ a1 * (β ^ 2 * (γ * b v * b u)) := by
      rw [mul_apply_eq_comp, mul_apply_eq_comp, ← adjoint_inner_left]
      calc _ ≤ ‖(adj (X j)) v‖ * ‖(Ct j k - C j k) (X k u)‖ := norm_inner_le_norm _ _
        _ ≤ (β * b v) * (a1 * γ * (β * b u)) := by
            gcongr
            · exact (hX j v).2
            · exact (norm_apply_le_of (hCd j k) _).trans (by gcongr; exact (hX k u).1)
        _ = _ := by ring
    rw [add_apply, add_apply, inner_add_right, inner_add_right]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    refine (add_le_add (add_le_add t1 t2) t3).trans ?_
    obtain ⟨-, k1, -⟩ := le_one_add_sq_mul hβ (show 0 ≤ D v * b u by positivity)
    obtain ⟨k2, -, -⟩ := le_one_add_sq_mul hβ (show 0 ≤ D v * D u by positivity)
    obtain ⟨-, k3, -⟩ := le_one_add_sq_mul hβ (show 0 ≤ b v * D u by positivity)
    obtain ⟨-, -, k4⟩ := le_one_add_sq_mul hβ (show 0 ≤ γ * b v * b u by positivity)
    have hsq : 0 ≤ (1 + β) ^ 2 := by positivity
    have e : (a0 + a1) * (1 + β) ^ 2 * P = a0 * ((1 + β) ^ 2 * (D v * b u) +
        (1 + β) ^ 2 * (D v * D u) + (1 + β) ^ 2 * (b v * D u)) + a0 * ((1 + β) ^ 2 * (γ * b v * b u))
        + a1 * ((1 + β) ^ 2 * P) := by rw [hP]; ring
    rw [e]
    have : 0 ≤ a0 * ((1 + β) ^ 2 * (γ * b v * b u)) := by positivity
    have hPa : (1 + β) ^ 2 * (γ * b v * b u) ≤ (1 + β) ^ 2 * P := by
      gcongr; rw [hP]; nlinarith [mul_nonneg hDv hDu, mul_nonneg hDv hbu, mul_nonneg hbv hDu]
    nlinarith [mul_le_mul_of_nonneg_left k1 ha0, mul_le_mul_of_nonneg_left k2 ha0,
      mul_le_mul_of_nonneg_left k3 ha0, mul_le_mul_of_nonneg_left (k4.trans hPa) ha1]
  rw [hA, add_apply, inner_add_right, sum_apply, sum_apply,
    inner_sum, inner_sum]
  refine (norm_add_le _ _).trans ?_
  have s1 : ‖∑ j, inner ℂ v ((ct j * E' j + (ct j - c j) * X j) u)‖ ≤
      n * ((b0 + b1) * (1 + β) ^ 2 * P) := by
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ _j : Fin n, (b0 + b1) * (1 + β) ^ 2 * P := Finset.sum_le_sum fun j _ => hlin j
      _ = _ := by simp
  have s2 : ‖∑ j, inner ℂ v ((∑ k, (E' j * Ct j k * Xt k + X j * Ct j k * E' k +
      X j * (Ct j k - C j k) * X k)) u)‖ ≤ n * (n * ((a0 + a1) * (1 + β) ^ 2 * P)) := by
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ _j : Fin n, n * ((a0 + a1) * (1 + β) ^ 2 * P) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [sum_apply, inner_sum]
          refine (norm_sum_le _ _).trans ?_
          calc _ ≤ ∑ _k : Fin n, (a0 + a1) * (1 + β) ^ 2 * P :=
                Finset.sum_le_sum fun k _ => hquad j k
            _ = _ := by simp
      _ = _ := by simp
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hQ : 0 ≤ (1 + β) ^ 2 * P := by positivity
  calc _ ≤ n * ((b0 + b1) * (1 + β) ^ 2 * P) + n * (n * ((a0 + a1) * (1 + β) ^ 2 * P)) :=
        add_le_add s1 s2
    _ = (n * (b0 + b1) + n ^ 2 * (a0 + a1)) * ((1 + β) ^ 2 * P) := by ring
    _ ≤ ((n + 1) ^ 2 * (b0 + b1 + a0 + a1)) * ((1 + β) ^ 2 * P) := by
        gcongr
        nlinarith [mul_nonneg hn (add_nonneg hb0 hb1), mul_nonneg hn (add_nonneg ha0 ha1)]
    _ = _ := by ring

end CriticalCounting.Walks.Prop31.FC
