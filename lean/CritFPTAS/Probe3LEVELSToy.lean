import CritFPTAS.Probe3LEVELSN15

/-!
# Probe round 3, track LEVELS: negative controls, CAP-RET, and a non-vacuity witness

Written 2026-12-23 (AI work, not a human check). Outside the root.

* `bk_row_fails` — a per-row bound (`E_ν X_i ≤ 1·(1 + K)` for every row) does **not** give the
  exponential moment `≤ Z`: with `t` rows the log-moment is `c t`, unbounded at fixed `Z`
  (derivation B §12.1 "BK-row"); the per-level form summed over rows (the hypothesis of
  `bk_level_sum`) fails for the same instance (`bk_row_not_level`).
* `bundle_hnorm_lower`, `bundle_toy` — a bundle of `N` rows with identical vectors forces the bilinear
  norm constant to be `≥ N·Σ_z ℓ_z b_z`, and no bound `E_ν Σ_J S² ≤ A|J| + κ′ KL` with `A < 1` and
  `κ′` independent of `N` holds (derivation B T4: why (N9) needs `H_i ≥ βr`).
* `windows_unweighted` — without `e^{−b₀m}` the window sum of a uniform per-window bound is unbounded
  in the number of window lengths (A5 V3, the twin of `n15_windows`).
* `capret_arith`, `capret_cap`, `capret_gates` — CAP-RET (derivation A §5.1, B T1/LV-8): a
  cycle-triggered cap with `R_i ≤ 2a + 5 log_d(1+a) + C` and `C₋ ≥ 2 + 5/log d + C` has `R_i ≤ H_i`,
  and if also `R_i ≤ F_i` both gates are empty below `R_i`: the row contributes only through (A1).
* `n15_level_nonvacuous` — all hypotheses of `n15_level` discharged in a concrete one-site instance
  with an open E-gate and an open A1-gate; the left side equals `3/4 > 0`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset Real CritFPTAS.SCProb
open Classical

namespace CritFPTAS.Probe3LEVELS

/-! ## BK-row: per-row bounds are not enough -/

/-- **BK-row negative control.** Rows `Fin t`, one level, `X ≡ 1`, `Ω = Unit`, `μ = 1`. Every row
satisfies the per-row bound `E_ν X_i ≤ 1·(1 + KL(ν‖μ))`, yet for every `c > 0` and every `Z` some `t`
gives `log E_μ exp(c Σ_i Σ_r e^{κ′r} X_{i,r}) > Z`. -/
theorem bk_row_fails (κ' c : ℝ) (hc : 0 < c) (Zc : ℝ) : ∃ t : ℕ,
    (∀ ν : Unit → ℝ, (∀ ω, 0 ≤ ν ω) → ∑ ω, ν ω = 1 → ∀ _i : Fin t,
      ∑ ω, ν ω * (1 : ℝ) ≤ 1 * (1 + kl ν (fun _ => (1 : ℝ)))) ∧
    Zc < Real.log (∑ ω : Unit, (fun _ => (1 : ℝ)) ω *
      Real.exp (c * ∑ _i : Fin t, ∑ r ∈ range 1, Real.exp (κ' * r) * (1 : ℝ))) := by
  obtain ⟨t, ht⟩ := exists_nat_gt (Zc / c)
  refine ⟨t, fun ν hν hν1 _ => ?_, ?_⟩
  · have hK := kl_nonneg_of_le ν (fun _ => (1 : ℝ)) hν (fun _ => zero_le_one)
      (fun _ h => absurd h one_ne_zero) (by rw [hν1]; simp)
    simp only [mul_one, hν1, one_mul]; linarith
  · have e : ∑ ω : Unit, (fun _ => (1 : ℝ)) ω *
        Real.exp (c * ∑ _i : Fin t, ∑ r ∈ range 1, Real.exp (κ' * r) * (1 : ℝ)) =
        Real.exp (c * t) := by simp
    rw [e, Real.log_exp]
    rw [div_lt_iff₀ hc] at ht
    linarith

/-- In the same instance the **per-level** hypothesis of `bk_level_sum` (with any constant `C` and
rate `κ`, at level `0`) fails as soon as `t > C·Z` — so the per-level form is what discriminates. -/
theorem bk_row_not_level (C κ Zc : ℝ) (t : ℕ) (ht : C * Zc < t) :
    ¬ (∀ ν : Unit → ℝ, (∀ ω, 0 ≤ ν ω) → ∑ ω, ν ω = 1 →
      (∀ ω, (fun _ => (1 : ℝ)) ω = 0 → ν ω = 0) →
      ∀ r : ℕ, r < 1 → ∑ ω, ν ω * ∑ _i : Fin t, (1 : ℝ) ≤
        C * Real.exp (-κ * r) * (Zc + kl ν (fun _ => (1 : ℝ)))) := by
  intro h
  have h0 := h (fun _ => 1) (fun _ => zero_le_one) (by simp) (fun _ h => h) 0 Nat.zero_lt_one
  have hkl : kl (fun _ : Unit => (1 : ℝ)) (fun _ => (1 : ℝ)) = 0 := by simp [kl]
  rw [hkl] at h0
  simp at h0
  linarith

/-! ## Bundles: why (N9) needs the separation `H_i ≥ βr` -/

/-- **Bundle lower bound for the norm constant.** If all rows of `J` share the vectors `ℓ, b`, any `κ`
in the bilinear hypothesis of `SCProb.tilt_core` satisfies `|J|·(|J| Σ_z ℓ_z b_z) ≤ κ|J|`. -/
theorem bundle_hnorm_lower {χ Z : Type*} [Fintype Z] (J : Finset χ) (L B : χ → Z → ℝ)
    (ℓ b : Z → ℝ) (hL : ∀ x ∈ J, L x = ℓ) (hB : ∀ x ∈ J, B x = b) {κ : ℝ}
    (hnorm : ∀ y : χ → ℝ, (∀ x, 0 ≤ y x) →
      ∑ x ∈ J, ∑ x' ∈ J, y x * (∑ z, L x z * B x' z) * y x' ≤ κ * ∑ x ∈ J, y x ^ 2) :
    (J.card : ℝ) * (J.card * ∑ z, ℓ z * b z) ≤ κ * J.card := by
  have h := hnorm (fun _ => 1) (fun _ => zero_le_one)
  have e : ∀ x ∈ J, ∀ x' ∈ J, (1 : ℝ) * (∑ z, L x z * B x' z) * 1 = ∑ z, ℓ z * b z := by
    intro x hx x' hx'; rw [hL x hx, hB x' hx']; ring
  rw [sum_congr rfl fun x hx => sum_congr rfl fun x' hx' => e x hx x' hx'] at h
  simp only [sum_const, nsmul_eq_mul, one_pow] at h
  linarith

/-- The bundle law: `μ` uniform on `Bool`, `ν = δ_true`, `S = 1[σ = true]`. -/
def bundleMu : Bool → ℝ := fun _ => 1 / 2
def bundleNu : Bool → ℝ := fun b => if b then 1 else 0
def bundleS : Bool → ℝ := fun b => if b then 1 else 0

theorem bundle_kl : kl bundleNu bundleMu = Real.log 2 := by
  simp [kl, bundleNu, bundleMu]

/-- **Bundle toy (T4).** With `N` identical rows `S_i = 1[σ = true]`, `E_ν Σ_i S_i² = N` while
`KL(ν‖μ) = log 2`: for every `A < 1` and every `κ′`, some `N` violates
`E_ν Σ_i S_i² ≤ A N + κ′ KL(ν‖μ)`. So the KL coefficient of (N9) must grow with the bundle size;
(N6) excludes bundles only on `{H_i ≥ βr}`. -/
theorem bundle_toy (A κ' : ℝ) (hA : A < 1) : ∃ N : ℕ,
    A * N + κ' * kl bundleNu bundleMu < ∑ σ, bundleNu σ * ∑ _i : Fin N, bundleS σ ^ 2 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (κ' * Real.log 2 / (1 - A))
  refine ⟨N, ?_⟩
  rw [bundle_kl]
  have hsum : ∑ σ, bundleNu σ * ∑ _i : Fin N, bundleS σ ^ 2 = N := by
    simp [bundleNu, bundleS]
  rw [hsum]
  have h1 : 0 < 1 - A := by linarith
  rw [div_lt_iff₀ h1] at hN
  nlinarith

/-! ## (N9) is not the `w ≡ 1` case of (N9′) -/

/-- **G6's "(N9) is the w ≡ 1 case of (N9′)" is false** (G6-check, derivation A §3.3): (N9′) has
`W = 1`, so `w ≡ 1` would need `1 ≤ 1·d^{−|y|}`, which fails for `d > 1`, `|y| ≥ 1`. The parameter `W`
of `n9w` (with `W = d^{g+C_B}`, `wt_n9`) is the repair. -/
theorem n9_not_n9p_case {d : ℝ} (hd : 1 < d) {y : ℕ} (hy : 1 ≤ y) : ¬ ((1 : ℝ) ≤ 1 * (d ^ y)⁻¹) := by
  intro h
  rw [one_mul] at h
  have h1 : 1 < d ^ y := one_lt_pow₀ hd (by omega)
  have h2 : (d ^ y)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
  linarith

/-! ## Windows: the weight `e^{−b₀m}` is necessary -/

theorem sum_range_add_ge (c0 : ℕ) : ∀ N : ℕ, (N : ℝ) - 1 ≤ ∑ m ∈ range N, ((m : ℝ) + c0)
  | 0 => by simp
  | N + 1 => by
      rw [sum_range_succ]
      have ih := sum_range_add_ge c0 N
      have : (0 : ℝ) ≤ c0 := Nat.cast_nonneg _
      push_cast
      rcases Nat.eq_zero_or_pos N with h | h
      · subst h; simp
      · have : (1 : ℝ) ≤ N := by exact_mod_cast h
        linarith

/-- **Unweighted window sums are unbounded** (A5 V3; derivation B LV-4): a per-window bound `B > 0`
uniform in the window, summed over `N` lengths with `m + c₀` offsets and **no** weight, exceeds every
`C` for some `N`. Compare `n15_windows`. -/
theorem windows_unweighted (c0 : ℕ) {Bd : ℝ} (hB : 0 < Bd) (C : ℝ) : ∃ N : ℕ,
    C < ∑ m ∈ range N, ∑ _o ∈ range (m + c0), Bd := by
  obtain ⟨N, hN⟩ := exists_nat_gt (C / Bd + 1)
  refine ⟨N, ?_⟩
  have e : ∑ m ∈ range N, ∑ _o ∈ range (m + c0), Bd = Bd * ∑ m ∈ range N, ((m : ℝ) + c0) := by
    rw [mul_sum]; refine sum_congr rfl fun m _ => ?_
    rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  rw [e]
  have h1 := sum_range_add_ge c0 N
  have h2 : C / Bd < N - 1 := by linarith
  rw [div_lt_iff₀ hB] at h2
  nlinarith

/-! ## CAP-RET: near cycles do not open gates below `R_i` -/

/-- **CAP-RET, arithmetic** (derivation A §5.1, B T1): for `d > 1`, `a ≥ 0`, `C ≥ 0` and
`C₋ ≥ 2 + 5/log d + C`: `2a + 5 log_d(1+a) + C < C₋(1+a)`. -/
theorem capret_arith {d a C Cm : ℝ} (hd : 1 < d) (ha : 0 ≤ a) (hC : 0 ≤ C)
    (hCm : 2 + 5 / Real.log d + C ≤ Cm) :
    2 * a + 5 * Real.log (1 + a) / Real.log d + C < Cm * (1 + a) := by
  have hl : 0 < Real.log d := Real.log_pos hd
  have h1 : Real.log (1 + a) ≤ a := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + a); linarith
  have h2 : 5 * Real.log (1 + a) / Real.log d ≤ 5 * a / Real.log d :=
    div_le_div_of_nonneg_right (by linarith) hl.le
  have h3 : (2 + 5 / Real.log d + C) * (1 + a) ≤ Cm * (1 + a) :=
    mul_le_mul_of_nonneg_right hCm (by linarith)
  have h4 : 0 < 5 / Real.log d := by positivity
  have e : (2 + 5 / Real.log d + C) * (1 + a) =
      2 + 2 * a + 5 / Real.log d + 5 * a / Real.log d + C + C * a := by ring
  nlinarith

/-- **CAP-RET, the cap**: the (P4) consequence `R_i ≤ 2a + 5 log_d(1+a) + C` of a cycle within
`B(v_i, a)` (named input; derivation A §5.1, B T1) and `C₋ ≥ 2 + 5/log d + C` give `R_i ≤ H_i`. -/
theorem capret_cap {d C : ℝ} (hd : 1 < d) (hC : 0 ≤ C) {Cm : ℕ} {a R : ℕ}
    (hCm : 2 + 5 / Real.log d + C ≤ Cm)
    (hR : (R : ℝ) ≤ 2 * a + 5 * Real.log (1 + a) / Real.log d + C) :
    (R : ℕ∞) ≤ capH Cm (a : ℕ∞) := by
  have h := capret_arith hd (Nat.cast_nonneg a) hC hCm
  have hlt : (R : ℝ) < (Cm * (1 + a) : ℕ) := by push_cast; linarith
  have : R ≤ Cm * (1 + a) := by exact_mod_cast hlt.le
  unfold capH
  exact_mod_cast this

/-- **CAP-RET, the gates**: if `R_i ≤ H_i` and `R_i ≤ F_i` then at every level `E_i(r) = 0` and
`A_i(r) = 1[r < R_i]1[ℓ ≤ r]D_i(r)`: only (A1) — retained marks, priced by the record — remains. -/
theorem capret_gates {Z ι : Type*} [Fintype Z] [DecidableEq Z] [Fintype ι] [DecidableEq ι]
    (r : ℕ) (R : ι → ℕ) (Hc Fc : ι → ℕ∞) (ell : ι → (Z → Bool) → ℕ)
    (S : ι × Fin 3 → (Z → Bool) → ℝ) (i : ι) (σ : Z → Bool)
    (hH : (R i : ℕ∞) ≤ Hc i) (hF : (R i : ℕ∞) ≤ Fc i) :
    Eval r R Hc Fc S i σ = 0 ∧
      Aval r R Hc ell S i σ = ind (r < R i) * ind (ell i σ ≤ r) * Dlev S i σ := by
  unfold Eval Aval
  by_cases h1 : r < R i
  · have hr : (r : ℕ∞) < R i := by exact_mod_cast h1
    have nH : ¬ Hc i ≤ (r : ℕ∞) := fun h => absurd (lt_of_lt_of_le hr hH) (not_lt.2 h)
    have nF : ¬ Fc i ≤ (r : ℕ∞) := fun h => absurd (lt_of_lt_of_le hr hF) (not_lt.2 h)
    rw [ind_false (p := Fc i ≤ (r : ℕ∞) ∧ (r : ℕ∞) < Hc i) (fun h => nF h.1), ind_false nH]
    constructor <;> ring
  · rw [ind_false h1]; constructor <;> ring

/-! ## Non-vacuity of `n15_level` -/

/-- The uniform law on the configurations of one site. -/
def wMu : (Unit → Bool) → ℝ := fun _ => 1 / 2

theorem wMu_sum : ∑ σ, wMu σ = 1 := by
  simp only [wMu, sum_const, card_univ, nsmul_eq_mul]
  rw [Fintype.card_fun, Fintype.card_unit, Fintype.card_bool]; norm_num

theorem wMu_hbRes (σ : Unit → Bool) : hbRes wMu () σ = if σ () then 1 / 2 else -(1 / 2) := by
  unfold hbRes wMu; split_ifs <;> norm_num

/-- The witness rows: one nested change (`k = 0`) equal to the heat-bath residual, two zero changes. -/
def wS : Unit × Fin 3 → (Unit → Bool) → ℝ := fun x σ => if x.2 = 0 then hbRes wMu () σ else 0
def wc : Unit × Fin 3 → Unit → (Unit → Bool) → ℝ := fun x _ _ => if x.2 = 0 then 1 else 0
def wL : Unit × Fin 3 → Unit → ℝ := fun x _ => if x.2 = 0 then 1 else 0

theorem w_norm (J : Finset (Unit × Fin 3)) : ∀ y : Unit × Fin 3 → ℝ, (∀ x, 0 ≤ y x) →
    ∑ x ∈ J, ∑ x' ∈ J, y x * (∑ z, wL x z * wL x' z) * y x' ≤ 1 * ∑ x ∈ J, y x ^ 2 := by
  intro y _
  have hM0 : ∀ x x' : Unit × Fin 3, 0 ≤ ∑ z, wL x z * wL x' z := fun x x' =>
    sum_nonneg fun z _ => by unfold wL; split_ifs <;> norm_num
  have hrow1 : ∀ x : Unit × Fin 3, ∑ x' ∈ J, ∑ z, wL x z * wL x' z ≤ 1 := by
    intro x
    calc ∑ x' ∈ J, ∑ z, wL x z * wL x' z ≤ ∑ x', ∑ z, wL x z * wL x' z :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x' _ _ => hM0 x x'
      _ ≤ 1 := by
          simp only [wL, Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.univ_unit,
            sum_singleton]
          split_ifs <;> simp_all
  have hcol1 : ∀ x' : Unit × Fin 3, ∑ x ∈ J, ∑ z, wL x z * wL x' z ≤ 1 := by
    intro x'
    calc ∑ x ∈ J, ∑ z, wL x z * wL x' z ≤ ∑ x, ∑ z, wL x z * wL x' z :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => hM0 x x'
      _ ≤ 1 := by
          simp only [wL, Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.univ_unit,
            sum_singleton]
          split_ifs <;> simp_all
  exact schur_bilinear J (fun x x' => ∑ z, wL x z * wL x' z) hM0 (fun x _ => hrow1 x)
    (fun x' _ => hcol1 x') y

theorem w_flip (x : Unit × Fin 3) (z : Unit) (σ : Unit → Bool) :
    |wS x σ - wS x (flipAt σ z)| ≤ wL x z := by
  have hf : flipAt σ z () = !σ () := by simp [flipAt]
  unfold wS wL
  split_ifs with h
  · rw [wMu_hbRes, wMu_hbRes, hf]
    cases σ () <;> norm_num
  · simp

theorem w_abs (x : Unit × Fin 3) (σ : Unit → Bool) : |wS x σ| ≤ 1 := by
  unfold wS; split_ifs
  · rw [wMu_hbRes]; split_ifs <;> norm_num
  · simp

theorem w_klself : kl wMu wMu = 0 := by simp [kl, wMu]

theorem w_entR : entR wMu (fun _ : Unit → Bool => ()) = 0 := by
  simp only [entR, Fintype.univ_unit, sum_singleton]
  simp [wMu_sum]

/-- The level value of the witness: `A² + |E| = 1/4 + 1/2` at every configuration. -/
theorem w_value (σ : Unit → Bool) :
    Aval 1 (fun _ => 2) (fun _ => capH 2 ((fun _ : Unit => (0 : ℕ∞)) ())) (fun _ _ => 0) wS () σ ^ 2 +
      |Eval 1 (fun _ => 2) (fun _ => capH 2 ((fun _ : Unit => (0 : ℕ∞)) ()))
        (fun _ => capH 1 ((fun _ : Unit => (0 : ℕ∞)) ())) wS () σ| = 3 / 4 := by
  have hD : Dlev wS () σ = hbRes wMu () σ := by
    simp [Dlev, wS]
  have h2 : capH 2 (0 : ℕ∞) = 2 := by simp [capH]
  have h1 : capH 1 (0 : ℕ∞) = 1 := by simp [capH]
  have n21 : ¬ ((2 : ℕ∞) ≤ ((1 : ℕ) : ℕ∞)) := by
    rw [Nat.cast_one]; exact not_le.2 (by exact_mod_cast (by norm_num : (1 : ℕ) < 2))
  have l12 : ((1 : ℕ) : ℕ∞) < 2 := by
    rw [Nat.cast_one]; exact_mod_cast (by norm_num : (1 : ℕ) < 2)
  have l11 : (1 : ℕ∞) ≤ ((1 : ℕ) : ℕ∞) := by rw [Nat.cast_one]
  unfold Aval Eval
  simp only [h2, h1]
  rw [ind_true (by norm_num : 1 < 2), ind_true (by norm_num : 0 ≤ 1), ind_false n21,
    ind_true (p := (1 : ℕ∞) ≤ ((1 : ℕ) : ℕ∞) ∧ ((1 : ℕ) : ℕ∞) < 2) ⟨l11, l12⟩, hD, wMu_hbRes]
  split_ifs <;> norm_num [abs_of_pos, abs_of_neg]

/-- **Non-vacuity of `n15_level`.** In the one-site instance (`Z = ι = P = ρ = Unit`, uniform `μ = ν`,
`a⁻ = a⁺ = 0`, `C₋ = 2`, `C₊ = 1`, `M₀ = 1`, `r = 1`, `R = 2`, `ℓ = 0`, one nested change equal to
the heat-bath residual, all rates `0`) every hypothesis of `n15_level` is discharged by a proof,
the E-gate `F ≤ r < H` and the A1-gate `ℓ ≤ r < H` are open, and the left side equals `3/4 > 0`. -/
theorem n15_level_nonvacuous :
    let lhs := ∑ σ, wMu σ * ∑ i : Unit,
      (Aval 1 (fun _ => 2) (fun i => capH 2 ((fun _ : Unit => (0 : ℕ∞)) ((fun _ => ()) i)))
          (fun _ _ => 0) wS i σ ^ 2 +
        |Eval 1 (fun _ => 2) (fun i => capH 2 ((fun _ : Unit => (0 : ℕ∞)) ((fun _ => ()) i)))
          (fun i => capH 1 ((fun _ : Unit => (0 : ℕ∞)) ((fun _ => ()) i))) wS i σ|)
    lhs = 3 / 4 ∧
    lhs ≤ Cn15 1 1 1 1 1 1 1 0 *
      Real.exp (-(kappa0 0 0 0 0 0 0 0 2 1 1) * (1 : ℕ)) * (1 + kl wMu wMu) := by
  intro lhs
  have hval : lhs = 3 / 4 := by
    show ∑ σ, wMu σ * ∑ _i : Unit, _ = 3 / 4
    simp only [Fintype.univ_unit, sum_singleton]
    rw [sum_congr rfl fun σ _ => by rw [w_value σ]]
    rw [← sum_mul, wMu_sum, one_mul]
  refine ⟨hval, ?_⟩
  have hb : ∀ σ, 0 < wMu σ → 0 < wMu (flipAt σ ()) := fun _ _ => by norm_num [wMu]
  exact n15_level (ι := Unit) (P := Unit) (ρ := Unit)
    (Cm := 2) (Cp := 1) (M0 := 1) (by norm_num) (by norm_num) le_rfl
    (C5 := 1) (b5 := 0) (mult := 1) (C1 := 1) (c1 := 0) (C2 := 1) (c2 := 0) (C3 := 1) (c3 := 0)
    (Csel := 1) (C13 := 1) (g13 := 0) (C14 := 0) (c14 := 0) (Ccand := 3) (bcand := 0) (δ := 0)
    zero_le_one le_rfl zero_le_one zero_le_one zero_le_one zero_le_one zero_le_one zero_le_one
    le_rfl le_rfl (by norm_num) (by norm_num)
    (g := 0) (A0 := 0) (M := 0) (Nstar := 0) le_rfl
    wMu (fun _ => by norm_num [wMu]) wMu_sum wMu (fun _ => by norm_num [wMu]) wMu_sum
    (fun _ h => h) 1 (by norm_num) (Zc := 1) zero_le_one
    (fun _ => ()) (fun _ => 0) (fun _ => 0) (fun _ => 2) (fun _ _ => 0)
    wS (fun _ _ => 0) wc wL wL
    (fun x z => by unfold wL; split_ifs <;> norm_num) (fun x z => by unfold wL; split_ifs <;> norm_num)
    (fun _ => 0) (fun _ => ()) (fun _ _ => True) (fun _ => 1) (fun _ _ => False)
    (κ1 := 1) (κ2 := 1) (a := 0)
    -- (N5), multiplicity
    (fun h => by simp [ind])
    (fun h => by simp [ind])
    (fun p => by simp [ind])
    -- (N7)
    (fun x _ σ _ => by
      simp only [wS, wc, Fintype.univ_unit, sum_singleton, add_zero]
      split_ifs <;> simp)
    (fun x _ z σ => rfl)
    (fun x _ z σ _ => by unfold wc wL; split_ifs <;> norm_num)
    (fun x _ σ _ => by simp)
    (fun x _ z σ _ _ => w_flip x z σ)
    -- individual rows
    (fun x _ _ => by
      simp only [wL, Fintype.univ_unit, sum_singleton, Nat.cast_one, mul_one, neg_zero,
        Real.exp_zero]
      split_ifs <;> norm_num)
    -- norms
    zero_le_one (by simp) (w_norm _)
    zero_le_one (by simp) (w_norm _)
    -- record
    (fun _ _ _ _ _ => trivial)
    (fun q => by simp only [Fintype.univ_unit, sum_singleton, mul_one]; exact ind_le_one _)
    (fun _ => zero_le_one)
    (by rw [w_entR, w_klself]; simp [wMu_sum])
    -- marks and (N14)
    w_abs le_rfl (by simp) (fun x σ _ _ h => absurd h (by simp))
    (fun I _ => by simp [ind])
