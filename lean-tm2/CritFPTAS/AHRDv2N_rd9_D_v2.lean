import CritFPTAS.AHM2v2Defs
import CritFPTAS.ahm2bFinal

/-!
# ahm2v2 node `rd9_D_v2` (RD9v2): the bare `2a_H`-moment of `D` at each hidden datum

Frozen statement: `AHRDv2Nodes.lean` (`CritFPTAS.AH.rd9_D_v2`); design report
`formalization/reports/AHM2V2-design.md` §6.  `may_assume`: FIBRE `fibre_hyps` (the explicit hypothesis
`H_fibre_hyps`).  Root theorems used directly: `AH.r22_sum`, `AH.mart_holder` (`ahm2bFinal`).

Proof: `rd9D_h_bound_at` is the v1 lemma `N.rd9D_h_bound` (`ahm2bN_rd9_D.lean:1397–1545`) **copied**, with the
model's `RDHyps` at a separate threshold `T'` (its kernel lemmas `rd9D_Db_eq`, `rd9DBeta_past`,
`rd9D_ker_moment` and `bslBd` do not read the mask) and the last step `_ ≤ _ := hH.b26` removed, so the bound
is the square root of the (B26) integrand at the true threshold.  `rd9_D_v2` is the v1 `N.rd9_D` proof
(`:1548–1645`) copied, on the fibre `𝓜₂.fibre η₂` (threshold −1, same `K`, `ε`) at the point `()`, with a
`change` of the goal to the (B26) integrand `b26At` at `η₂` (repair R-M2 proof change 2).
-/

namespace CritFPTAS.AH.N2

open Finset MeasureTheory CritFPTAS.AH.N

section Assembly2

variable {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} {P : DirectedProblem V d}
  {Qd : Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ} {𝓜 : RDModel P Qd t H Qlen r₁ κ c B}
  {K : RDConst} {ε ξ Ccap : ℝ} {Dp : V → ℝ} {rb bexp n : ℕ} {s T : ℝ} {R : ℕ}

/-- **RD9 at fixed readout hidden data `h`, before (B26)** (the v1 `N.rd9D_h_bound`, copied: the model's
`RDHyps` may be at another mask threshold `T'` — the kernel lemmas do not read the mask — and the bound
stops at the square root of the (B26) integrand at the true threshold `T`). -/
theorem rd9D_h_bound_at
    (H_mart_holder : ∀ {α : Type} [Fintype α] {n : ℕ} (K : SeqKer α n)
      (Y A : Fin n → (Fin n → α) → ℝ),
      (∀ j ω, 0 ≤ Y j ω) →
      (∀ j ω ω', (∀ i, i ≤ j → ω i = ω' i) → Y j ω = Y j ω') →
      (∀ j ω ω', (∀ i, i < j → ω i = ω' i) → A j ω = A j ω') →
      (∀ j ω, ∑ a, K.κ j ω a * Y j (Function.update ω j a) ≤ Real.exp (A j ω)) →
      ∀ (Vf : (Fin n → α) → ℝ), (∀ ω, 0 ≤ Vf ω) → ∀ {r : ℝ}, 1 < r →
      ∑ ω, K.law ω * (Vf ω * ∏ j, Y j ω ^ (1 / r)) ≤
        (∑ ω, K.law ω * (Vf ω ^ (r / (r - 1)) *
          Real.exp (r / (r - 1) / r * ∑ j, A j ω))) ^ ((r - 1) / r))
    (hd : 2 ≤ d) {T' : ℝ} (hH : RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s T' R)
    (hκ : 0 < κ ∧ κ < 1) (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ))
    (hξ0 : 0 < ξ) (hξ1 : ξ < 1) {t₀ C₂₂ b ε' aH δ2 δq C : ℝ} (ht₀ : 0 < t₀) (ht₀1 : t₀ ≤ 1)
    (hC₂₂ : 0 ≤ C₂₂) (hε'b : ε' ≤ b)
    (hR22 : ∀ mm G : ℕ, 1 ≤ mm → G ≤ mm → ∀ S : Finset (ℕ × ℕ),
      (∀ x ∈ S, 1 ≤ x.1 ∧ mm ≤ G + x.2 + K.Clen * x.1) →
        (∑ x ∈ S, (K.Cε * t₀) ^ x.1 * Real.exp (ε * ((mm : ℝ) + x.2 + G)) * thetaW d ^ x.2 *
          ((d : ℝ) ^ G)⁻¹) / pm ξ mm ≤
          C₂₂ * t₀ * Real.exp (-b * ((mm : ℝ) - G) + ε' * mm) * ((d : ℝ) ^ G)⁻¹)
    (y : Fin 6 → ℂ) (hy0 : ∀ i : Fin 6, (i : ℕ) < 3 → ‖y i‖ = t₀) (hy3 : ‖y 3‖ ≤ 1)
    (haH : 1 ≤ aH)
    (hC : ∀ z : ℂ, ‖1 + z‖ ^ (4 * aH) ≤
      1 + (4 * aH) * z.re + C * (‖z‖ ^ (2 : ℝ) + ‖z‖ ^ (4 * aH)))
    (hC0 : 0 ≤ C) (hδ2 : 0 < δ2) (hδ2p : δ2 ≤ Real.log d - (2 - 1) * (-Real.log κ) - 2 * ε')
    (hδq : 0 < δq) (hδqp : δq ≤ Real.log d - (4 * aH - 1) * (-Real.log κ) - (4 * aH) * ε')
    (hsmall : C * (rd9DConst d c K.Bmax C₂₂ 2 δ2 + rd9DConst d c K.Bmax C₂₂ (4 * aH) δq) *
      t₀ ^ 2 ≤ K.c26)
    (η : 𝓜.ΦHid) (h : 𝓜.Hd) :
    ∑ w : Word d t, ∑ ρ : Fin t → Fin m, ∑ hits : Fin (t + 1) → Fin (H + 1),
        mass d t * postW Qd w ρ * (∏ τ : Fin (t + 1), revHitLaw d H κ c τ (hits τ)) *
          (rd9DVb P n T w * ‖MvPolynomial.aeval y (𝓜.Db ξ w ρ η h hits)‖ ^ (2 * aH)) ≤
      Real.sqrt (bareE P Qd n T t (fun w _ => Real.exp (K.c26 *
        ∑ j ∈ Finset.range (t + 1), ∑ x : Fin d, ‖𝓜.Bsl w j x‖ ^ 2))) := by
  set q := 4 * aH with hqdef
  have hq2 : 2 ≤ q := by rw [hqdef]; linarith
  set Kr := rd9DKer Qd hd H hκ hc t with hKr
  set β := rd9DBeta 𝓜 ξ η h y with hβ
  set Vf : (Fin t → RD9Alph d m H) → ℝ := fun ω => rd9DVb P n T (rd9DW ω) with hVf
  set Rw : Word d t → ℝ := fun w => ∑ j ∈ Finset.range (t + 1), ∑ x : Fin d, ‖𝓜.Bsl w j x‖ ^ 2
    with hRw
  have hVf0 : ∀ ω, 0 ≤ Vf ω := fun ω => rd9DVb_nonneg P n T _
  have hlaw0 : ∀ ω, 0 ≤ Kr.law ω := fun ω => Kr.law_nonneg ω
  -- Step 1: transfer to the experiment
  have hPi : ∀ (ω : Fin t → RD9Alph d m H) (b' : Fin (H + 1)),
      ‖MvPolynomial.aeval y (𝓜.Db ξ (rd9DW ω) (rd9DRho ω) η h (rd9DHits ω b'))‖ ^ (2 * aH) =
        ∏ j, (‖1 + rd9DZ β j ω (ω j)‖ ^ q) ^ (1 / (2 : ℝ)) := by
    intro ω b'
    rw [rd9D_Db_eq hd hH η h y ω b', norm_prod,
      ← Real.finsetProd_rpow _ _ (fun j _ => norm_nonneg _)]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← Real.rpow_mul (norm_nonneg _), hqdef]
    congr 1
    ring
  have hstep1 : ∑ w : Word d t, ∑ ρ : Fin t → Fin m, ∑ hits : Fin (t + 1) → Fin (H + 1),
        mass d t * postW Qd w ρ * (∏ τ : Fin (t + 1), revHitLaw d H κ c τ (hits τ)) *
          (rd9DVb P n T w * ‖MvPolynomial.aeval y (𝓜.Db ξ w ρ η h hits)‖ ^ (2 * aH)) =
      ∑ ω, Kr.law ω * (Vf ω * ∏ j, (‖1 + rd9DZ β j ω (ω j)‖ ^ q) ^ (1 / (2 : ℝ))) := by
    rw [rd9D_transfer Qd hd hκ hc (fun w ρ hits =>
      rd9DVb P n T w * ‖MvPolynomial.aeval y (𝓜.Db ξ w ρ η h hits)‖ ^ (2 * aH))]
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp only [hPi]
    rw [← Finset.sum_mul, ← Finset.mul_sum, rd9_D_revHitLaw_sum, mul_one]
  -- Step 2: the compensator is dominated by `c₂₆ ∑_j R⁰_j`
  have hA : ∀ ω, ∑ j, C * ∑ a, Kr.κ j ω a *
      (‖rd9DZ β j ω a‖ ^ (2 : ℝ) + ‖rd9DZ β j ω a‖ ^ q) ≤ K.c26 * Rw (rd9DW ω) := by
    intro ω
    have hj : ∀ j : Fin t, C * ∑ a, Kr.κ j ω a *
        (‖rd9DZ β j ω a‖ ^ (2 : ℝ) + ‖rd9DZ β j ω a‖ ^ q) ≤
        K.c26 * ∑ x : Fin d, ‖𝓜.Bsl (rd9DW ω) j x‖ ^ 2 := by
      intro j
      have h2 := rd9D_ker_moment hd hH hκ hc hξ0 hξ1 ht₀ ht₀1 hC₂₂ hε'b hR22 y hy0 hy3
        (p := 2) le_rfl hδ2 hδ2p η h j ω
      have hqm := rd9D_ker_moment hd hH hκ hc hξ0 hξ1 ht₀ ht₀1 hC₂₂ hε'b hR22 y hy0 hy3
        (p := q) hq2 hδq hδqp η h j ω
      have hR0 : 0 ≤ ∑ x : Fin d, ‖𝓜.Bsl (rd9DW ω) j x‖ ^ 2 := by positivity
      have hsplit : ∑ a, Kr.κ j ω a * (‖rd9DZ β j ω a‖ ^ (2 : ℝ) + ‖rd9DZ β j ω a‖ ^ q) =
          ∑ a, Kr.κ j ω a * ‖rd9DZ β j ω a‖ ^ (2 : ℝ) + ∑ a, Kr.κ j ω a * ‖rd9DZ β j ω a‖ ^ q := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => mul_add _ _ _
      rw [hsplit]
      calc C * (∑ a, Kr.κ j ω a * ‖rd9DZ β j ω a‖ ^ (2 : ℝ) +
            ∑ a, Kr.κ j ω a * ‖rd9DZ β j ω a‖ ^ q)
          ≤ C * (rd9DConst d c K.Bmax C₂₂ 2 δ2 * t₀ ^ 2 *
              ∑ x : Fin d, ‖𝓜.Bsl (rd9DW ω) j x‖ ^ 2 +
            rd9DConst d c K.Bmax C₂₂ q δq * t₀ ^ 2 * ∑ x : Fin d, ‖𝓜.Bsl (rd9DW ω) j x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (add_le_add h2 hqm) hC0
        _ = C * (rd9DConst d c K.Bmax C₂₂ 2 δ2 + rd9DConst d c K.Bmax C₂₂ q δq) * t₀ ^ 2 *
              ∑ x : Fin d, ‖𝓜.Bsl (rd9DW ω) j x‖ ^ 2 := by ring
        _ ≤ K.c26 * ∑ x : Fin d, ‖𝓜.Bsl (rd9DW ω) j x‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hsmall hR0
    refine (Finset.sum_le_sum fun j _ => hj j).trans ?_
    rw [← Finset.mul_sum]
    have hc26 : 0 ≤ K.c26 := by
      have := hsmall
      have h0 : 0 ≤ C * (rd9DConst d c K.Bmax C₂₂ 2 δ2 + rd9DConst d c K.Bmax C₂₂ q δq) * t₀ ^ 2 := by
        have hB0 : 0 ≤ K.Bmax := (norm_nonneg _).trans (hH.bslBd (rd9DW ω) 0 ⟨0, by omega⟩)
        have := rd9DConst_nonneg d hc.1 (Bmax := K.Bmax) (C₂₂ := C₂₂) (p := 2) hB0 hC₂₂ hδ2
        have := rd9DConst_nonneg d hc.1 (Bmax := K.Bmax) (C₂₂ := C₂₂) (p := q) hB0 hC₂₂ hδq
        positivity
      linarith
    refine mul_le_mul_of_nonneg_left ?_ hc26
    rw [hRw]
    simp only
    rw [Fin.sum_univ_eq_sum_range (fun j => ∑ x : Fin d, ‖𝓜.Bsl (rd9DW ω) j x‖ ^ 2) t]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (Nat.le_succ t))
      (fun j _ _ => by positivity)
  -- Step 3: MART-H at `r = 2`
  have hmart := rd9D_mart_apply H_mart_holder Qd hd hκ hc β
    (fun j ω ω' hω => rd9DBeta_past hd hH η h y j ω ω' hω) hC Vf hVf0
  -- Step 4: back to the bare law and (B26)
  have hback : ∑ ω, Kr.law ω * (Vf ω * Real.exp (K.c26 * Rw (rd9DW ω))) =
      bareE P Qd n T t (fun w _ => Real.exp (K.c26 * Rw w)) := by
    rw [rd9D_bareE_eq]
    have e1 : ∀ ω, Kr.law ω * (Vf ω * Real.exp (K.c26 * Rw (rd9DW ω))) =
        ∑ b' : Fin (H + 1), Kr.law ω * revHitLaw d H κ c t b' *
          (rd9DVb P n T (rd9DW ω) * Real.exp (K.c26 * Rw (rd9DW ω))) := by
      intro ω
      rw [← Finset.sum_mul, ← Finset.mul_sum, rd9_D_revHitLaw_sum, mul_one]
    simp_rw [e1]
    rw [← rd9D_transfer Qd hd hκ hc (fun w _ _ => rd9DVb P n T w * Real.exp (K.c26 * Rw w))]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun ρ _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, rd9D_sum_prod_revHitLaw, mul_one]
    ring
  have hinner : ∑ ω, Kr.law ω * (Vf ω ^ (2 : ℝ) * Real.exp (∑ j, C * ∑ a, Kr.κ j ω a *
      (‖rd9DZ β j ω a‖ ^ (2 : ℝ) + ‖rd9DZ β j ω a‖ ^ q))) ≤
      bareE P Qd n T t (fun w _ => Real.exp (K.c26 * Rw w)) := by
    have hpt : ∀ ω, Kr.law ω * (Vf ω ^ (2 : ℝ) * Real.exp (∑ j, C * ∑ a, Kr.κ j ω a *
        (‖rd9DZ β j ω a‖ ^ (2 : ℝ) + ‖rd9DZ β j ω a‖ ^ q))) ≤
        Kr.law ω * (Vf ω * Real.exp (K.c26 * Rw (rd9DW ω))) := by
      intro ω
      refine mul_le_mul_of_nonneg_left ?_ (hlaw0 ω)
      have hV2 : Vf ω ^ (2 : ℝ) ≤ Vf ω := by
        rw [Real.rpow_two]
        have h1 := rd9DVb_le_one P n T (rd9DW ω)
        nlinarith [hVf0 ω]
      exact mul_le_mul hV2 (Real.exp_le_exp.2 (hA ω)) (Real.exp_pos _).le (hVf0 ω)
    calc _ ≤ ∑ ω, Kr.law ω * (Vf ω * Real.exp (K.c26 * Rw (rd9DW ω))) :=
          Finset.sum_le_sum fun ω _ => hpt ω
      _ = bareE P Qd n T t (fun w _ => Real.exp (K.c26 * Rw w)) := hback
  have hX0 : 0 ≤ ∑ ω, Kr.law ω * (Vf ω ^ (2 : ℝ) * Real.exp (∑ j, C * ∑ a, Kr.κ j ω a *
      (‖rd9DZ β j ω a‖ ^ (2 : ℝ) + ‖rd9DZ β j ω a‖ ^ q))) :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (hlaw0 ω)
      (mul_nonneg (Real.rpow_nonneg (hVf0 ω) _) (Real.exp_pos _).le)
  rw [hstep1, Real.sqrt_eq_rpow]
  exact hmart.trans (Real.rpow_le_rpow hX0 hinner (by norm_num))


end Assembly2

theorem rd9_D_v2
    (H_fibre_hyps : ∀ {d : ℕ} (_hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
      {P : DirectedProblem V d} {Qd : Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}
      (𝓜 : RDModel2 P Qd t H Qlen r₁ κ c B) (K : RDConst) (_hK : K.Ok) (ε ξ Ccap : ℝ)
      (Dp : V → ℝ) (rb bexp n : ℕ) (s T : ℝ) (R : ℕ)
      (_hH : RDHyps2 _hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R) (η₀ : 𝓜.base.ΦHid),
      RDHyps _hd (𝓜.fibre η₀) K ε ξ Ccap Dp rb bexp n s (-1) R)
    {d : ℕ} (hd : 2 ≤ d) {aH b ε' : ℝ} {κ c : ℚ}
    (haH : 2 ≤ aH) (hb : 0 < b) (hbθ : b < -Real.log (thetaW d)) (hε' : 0 < ε') (hε'b : ε' < b)
    (hκ : 0 < κ ∧ κ < 1) (hc : 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ))
    (hq : (4 * aH - 1) * (-Real.log κ) + 4 * aH * ε' < Real.log d) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ K : RDConst, K.Ok → ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ∀ ξ : ℝ, 0 < ξ → ξ ≤ ξ₀ → ∃ t₀D : ℝ, 0 < t₀D ∧
      ∀ t₀ : ℝ, 0 < t₀ → t₀ ≤ t₀D →
      ∀ {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} (P : DirectedProblem V d)
        (Qd : Quadrature d m) (Dp : V → ℝ) (rb bexp n t : ℕ) (s T : ℝ) (R : ℕ) {H Qlen r₁ B : ℕ}
        (𝓜 : RDModel2 P Qd t H Qlen r₁ κ c B) (Ccap : ℝ),
        RDHyps2 hd 𝓜 K ε ξ Ccap Dp rb bexp n s T R →
        ∀ (η : 𝓜.base.ΦHid) (y : Fin 6 → ℂ), y ∈ readTorus t₀ (K.rz B) (K.rvv B) (K.re B) →
          𝓜.base.bareRev ξ n T (fun w ρ h hits =>
              ‖MvPolynomial.aeval y (𝓜.Db2 ξ w ρ η h hits)‖ ^ (2 * aH)) ≤
            Real.sqrt (𝓜.b26At n T K.c26 η) := by
  have hθ0 : 0 < thetaW d := thetaW_pos hd
  have hθ1 : thetaW d < 1 := by
    have h1 := thetaW_lt hd
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have h2 : 1 / ((d : ℝ) - 1) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    linarith
  obtain ⟨ε₀, ξ₀, hε₀, hξ₀, hξ₀1, hR⟩ := CritFPTAS.AH.r22_sum hd hθ0 hθ1 hb hbθ hε'
  refine ⟨ε₀, hε₀, fun K hK ε hε hεε₀ => ⟨ξ₀, hξ₀, fun ξ hξ hξξ₀ => ?_⟩⟩
  have hK' := hK
  obtain ⟨-, -, -, -, -, hBmax, hrad, -, hCε, -, hc26, -, -⟩ := hK
  obtain ⟨C₂₂, t₂₂, hC₂₂, ht₂₂, hR22⟩ := hR ε ξ K.Cε hε hεε₀ hξ hξξ₀ hCε K.Clen
  obtain ⟨C, hC0, hC⟩ := one_add_rpow_le (4 * aH) (by linarith)
  have hlogκ : Real.log κ < 0 :=
    Real.log_neg (by exact_mod_cast hκ.1) (by exact_mod_cast hκ.2)
  set δ2 := Real.log d - (2 - 1) * (-Real.log κ) - 2 * ε' with hδ2def
  set δq := Real.log d - (4 * aH - 1) * (-Real.log κ) - (4 * aH) * ε' with hδqdef
  have hδq : 0 < δq := by rw [hδqdef]; linarith
  have hδ2 : 0 < δ2 := by
    rw [hδ2def]
    have h1 : (2 - 1) * (-Real.log κ) ≤ (4 * aH - 1) * (-Real.log κ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h2 : 2 * ε' ≤ 4 * aH * ε' := mul_le_mul_of_nonneg_right (by linarith) hε'.le
    linarith
  set C₀ := C * (rd9DConst d c K.Bmax C₂₂ 2 δ2 + rd9DConst d c K.Bmax C₂₂ (4 * aH) δq) with hC₀
  have hC₀0 : 0 ≤ C₀ := mul_nonneg hC0 (add_nonneg (rd9DConst_nonneg d hc.1 hBmax hC₂₂ hδ2)
    (rd9DConst_nonneg d hc.1 hBmax hC₂₂ hδq))
  refine ⟨min t₂₂ (min 1 (K.c26 / (C₀ + 1))),
    lt_min ht₂₂ (lt_min one_pos (div_pos hc26 (by linarith))), fun t₀ ht₀ ht₀D => ?_⟩
  intro V _ _ m P Qd Dp rb bexp n t s T R H Qlen r₁ B 𝓜₂ Ccap hH₂ η₂ y hy
  -- the fibre at the hidden datum `η₂` (FIBRE): a v1 instance with the same constants and loss
  let 𝓜 : RDModel P Qd t H Qlen r₁ κ c B := 𝓜₂.fibre η₂
  have hH : RDHyps hd 𝓜 K ε ξ Ccap Dp rb bexp n s (-1) R :=
    H_fibre_hyps hd 𝓜₂ K hK' ε ξ Ccap Dp rb bexp n s T R hH₂ η₂
  let η : 𝓜.ΦHid := ()
  change 𝓜.bareRev ξ n T (fun w ρ h hits =>
      ‖MvPolynomial.aeval y (𝓜.Db ξ w ρ η h hits)‖ ^ (2 * aH)) ≤
    Real.sqrt (bareE P Qd n T t (fun w _ => Real.exp (K.c26 *
      ∑ j ∈ Finset.range (t + 1), ∑ x : Fin d, ‖𝓜.Bsl w j x‖ ^ 2)))
  have ht₀2 : t₀ ≤ t₂₂ := ht₀D.trans (min_le_left _ _)
  have ht₀1 : t₀ ≤ 1 := ht₀D.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht₀c : t₀ ≤ K.c26 / (C₀ + 1) := ht₀D.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsmall : C₀ * t₀ ^ 2 ≤ K.c26 := by
    have h1 : t₀ ^ 2 ≤ t₀ := by nlinarith
    have h2 : (C₀ + 1) * t₀ ≤ K.c26 := by
      rw [le_div_iff₀ (by linarith)] at ht₀c
      linarith
    nlinarith
  obtain ⟨hy0, hy3, -, -⟩ := hy
  have hy3' : ‖y 3‖ ≤ 1 := by rw [hy3]; exact (hrad B).2.2.1
  have hξ1 : ξ < 1 := lt_of_le_of_lt hξξ₀ hξ₀1
  have hm : 0 < m := by
    by_contra h0
    obtain rfl : m = 0 := by omega
    have := Qd.exact 0 (Nat.zero_le _)
    simp at this
  have hhl := rd9D_hLaw hd hH hξ hξ1 (fun _ => (1, ⟨0, by omega⟩)) (fun _ => ⟨0, hm⟩) η
  rw [rd9D_bareRev_eq]
  calc ∑ h : 𝓜.Hd, 𝓜.hLaw ξ h * ∑ w : Word d t, ∑ ρ : Fin t → Fin m,
        ∑ hits : Fin (t + 1) → Fin (H + 1),
          mass d t * postW Qd w ρ * (∏ τ : Fin (t + 1), revHitLaw d H κ c τ (hits τ)) *
            (rd9DVb P n T w * ‖MvPolynomial.aeval y (𝓜.Db ξ w ρ η h hits)‖ ^ (2 * aH))
      ≤ ∑ h : 𝓜.Hd, 𝓜.hLaw ξ h *
          Real.sqrt (bareE P Qd n T t (fun w _ => Real.exp (K.c26 *
            ∑ j ∈ Finset.range (t + 1), ∑ x : Fin d, ‖𝓜.Bsl w j x‖ ^ 2))) :=
        Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left
          (rd9D_h_bound_at (@CritFPTAS.AH.mart_holder.{0}) hd hH hκ hc hξ hξ1 ht₀ ht₀1 hC₂₂ hε'b.le
            (hR22 t₀ ht₀ ht₀2) y hy0 hy3' (by linarith) hC hC0 hδ2 hδ2def.le hδq hδqdef.le
            hsmall η h) (hhl.1 h)
    _ = _ := by rw [← Finset.sum_mul, hhl.2, one_mul]


end CritFPTAS.AH.N2
