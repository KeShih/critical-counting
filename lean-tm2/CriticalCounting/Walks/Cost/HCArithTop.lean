import CriticalCounting.Walks.Cost.HCArith

/-!
# Walks/Cost/HCArithTop: cost of the top ratio, of `λ_c` and of `b₀`

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §3.3:

> For the top ratio approximate each `sech` by `1/C` within `θ/(16Δ)` before squaring and round
> the ratio within `θ/2`, since `λ ≤ 4`. Rounding each response anew bounds its bit length.
> … Compute the top ratio within `θ`, project it onto `[1, 1+λ]` and multiply the ratios exactly.

Monadic mirrors with value theorems and time bounds: `topTolM`, `invSqProdM`,
**`topRatioQM` (`topRatioQ`)**, `lamQM` (`lamQ`, `λ_c(d) = d^d/(d−1)^{d+1}`), **`b0QM`
(`b0Q`)**, `evalFM` (`evalF`), `topRatioM` (`topRatio`).

## Bit lengths

* `sizeQ_lamQ_le`: `sizeQ (lamQ d) ≤ SL d = (d+1)(3 size d + 8) + 4`;
* **`sizeQ_topRatioQ_le`**: for `0 ≤ λ`, `sizeQ (topRatioQ λ D θ y) ≤ 2 sizeQ λ + 4 sizeQ θ + 37`,
  independently of the number and the size of the angles (`1 + min(λ, r)` with `r` dyadic of
  mesh `2^{-gridExp(θ/2)}` in `[0, λ]`): "rounding each response anew bounds its bit length".

## Time bounds

`topRatioQM_time_le` (`≤ tTop k D Sy Sth Sl`), `lamQM_time_le` (`≤ tLam d`),
`b0QM_time_le`, `evalFM_time_le` (`≤ tLam d + tEvalF d Sq St (SL d)`), `topRatioM_time_le`.
-/

namespace CriticalCounting.Walks.Cost

open CriticalCounting.Ising.Cost TimeM Finset
open CriticalCounting.Walks.HardCore CriticalCounting.Walks.HardCore.Arith
open scoped Nat

/-! ## The top ratio -/

/-- `topTol D θ = θ/(16 D)`. -/
def topTolM (D : ℕ) (θ : ℚ) : TimeM ℚ := do
  let Dq ← castQ D
  let a ← mulQ 16 Dq
  divQ θ a

@[simp] theorem topTolM_val (D : ℕ) (θ : ℚ) : (topTolM D θ).val = topTol D θ := by
  simp only [topTolM, val_bind', castQ_v, mulQ_v, divQ_v, topTol]

theorem sizeQ_topTol_le (D : ℕ) (θ : ℚ) : sizeQ (topTol D θ) ≤ sizeQ θ + Nat.size D + 6 := by
  unfold topTol
  have e : (16 * (D : ℚ)) = ((16 * D : ℕ) : ℚ) := by push_cast; ring
  rw [e]
  have h1 := sizeQ_div_le θ ((16 * D : ℕ) : ℚ)
  rw [sizeQ_natCast] at h1
  have h2 := size_mul_le 16 D
  have h3 : Nat.size 16 = 5 := by decide
  omega

theorem topTolM_time_le (D : ℕ) (θ : ℚ) :
    (topTolM D θ).time ≤ (Nat.size D + 1) + (Nat.size D + 8) ^ 2 + (sizeQ θ + Nat.size D + 7) ^ 2 := by
  simp only [topTolM, time_bind', castQ_v, mulQ_v]
  have h16 : sizeQ (16 : ℚ) = 6 := by decide
  have e : (16 * (D : ℚ)) = ((16 * D : ℕ) : ℚ) := by push_cast; ring
  have h1 : (castQ D).time ≤ Nat.size D + 1 := le_of_eq rfl
  have h2 : (mulQ 16 (D : ℚ)).time ≤ (Nat.size D + 8) ^ 2 := by
    show (sizeQ 16 + sizeQ (D : ℚ) + 1) ^ 2 ≤ _
    rw [h16, sizeQ_natCast]; exact Nat.pow_le_pow_left (by omega) 2
  have h3 : (divQ θ (16 * (D : ℚ))).time ≤ (sizeQ θ + Nat.size D + 7) ^ 2 := by
    show (sizeQ θ + sizeQ (16 * (D : ℚ)) + 1) ^ 2 ≤ _
    rw [e, sizeQ_natCast]
    have := size_mul_le 16 D
    have h5 : Nat.size 16 = 5 := by decide
    exact Nat.pow_le_pow_left (by omega) 2
  omega

/-- `∏_i C(y_i)^{-2}`. -/
def invSqProdM (m : ℕ) {k : ℕ} (y : Fin k → ℚ) : TimeM ℚ :=
  prodL (fun i => do
    let c ← CpolyQM m (y i)
    let ci ← divQ 1 c
    mulQ ci ci) (List.finRange k)

theorem invSqProdM_val (m : ℕ) {k : ℕ} (y : Fin k → ℚ) :
    (invSqProdM m y).val = ∏ i, ((CpolyQ m (y i))⁻¹) ^ 2 := by
  rw [invSqProdM, prodL_val, Fin.prod_univ_def]
  congr 1
  apply List.map_congr_left
  intro i _
  rw [val_bind', ← CpolyQM_val]
  simp only [val_bind', divQ_v, mulQ_v, one_div, sq]

/-- **The top ratio** (`topRatioQ`). -/
def topRatioQM (lam : ℚ) (D : ℕ) (θ : ℚ) {k : ℕ} (y : Fin k → ℚ) : TimeM ℚ := do
  let tol ← topTolM D θ
  let g ← gridExpM tol
  let g2 ← mulN 2 g
  let m ← addN 4 g2
  let P ← invSqProdM m y
  let od ← mulQ lam P
  let θ2 ← divQ θ 2
  let r ← roundDownM od θ2
  let c ← hc_leQ lam r
  addQ 1 (if c then lam else r)

theorem topRatioQ_eq (lam : ℚ) (D : ℕ) (θ : ℚ) {k : ℕ} (y : Fin k → ℚ) :
    topRatioQ lam D θ y = 1 + min lam (roundDown (lam * ∏ i,
      ((CpolyQ (4 + 2 * gridExp (topTol D θ)) (y i))⁻¹) ^ 2) (θ / 2)) := rfl

@[simp] theorem topRatioQM_val (lam : ℚ) (D : ℕ) (θ : ℚ) {k : ℕ} (y : Fin k → ℚ) :
    (topRatioQM lam D θ y).val = topRatioQ lam D θ y := by
  simp only [topRatioQM, val_bind', topTolM_val, gridExpM_val, mulN_v, addN_v, invSqProdM_val,
    mulQ_v, divQ_v, roundDownM_val, leQ_v, addQ_v]
  rw [topRatioQ_eq, min_def]
  by_cases h : lam ≤ roundDown (lam * ∏ i,
      ((CpolyQ (4 + 2 * gridExp (topTol D θ)) (y i))⁻¹) ^ 2) (θ / 2)
  · simp only [h, decide_true, if_true]
  · simp only [h, decide_false, Bool.false_eq_true, if_false]

/-- The rounded odds lie in `[0, λ]` on the grid `2^{-e}`. -/
theorem roundDown_odds_grid {lam : ℚ} (hl : 0 ≤ lam) (m : ℕ) {k : ℕ} (y : Fin k → ℚ) (δ : ℚ) :
    OnGrid (2 ^ gridExp δ) (lam.num.natAbs + 1)
      (roundDown (lam * ∏ i, ((CpolyQ m (y i))⁻¹) ^ 2) δ) ∧
    0 ≤ roundDown (lam * ∏ i, ((CpolyQ m (y i))⁻¹) ^ 2) δ := by
  set P := ∏ i, ((CpolyQ m (y i))⁻¹) ^ 2 with hP
  have hP0 : 0 ≤ P := prod_nonneg fun i _ => sq_nonneg _
  have hP1 : P ≤ 1 := by
    apply prod_le_one₀ (fun i _ => sq_nonneg _)
    intro i _
    have h1 := one_le_CpolyQ m (y i)
    have h2 : (CpolyQ m (y i))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    have h3 : 0 ≤ (CpolyQ m (y i))⁻¹ := inv_nonneg.mpr (by linarith)
    nlinarith
  have hod0 : 0 ≤ lam * P := mul_nonneg hl hP0
  have hodl : lam * P ≤ lam := by nlinarith
  have hr0 := roundDown_nonneg hod0 δ
  have hrl := (roundDown_le (lam * P) δ).trans hodl
  refine ⟨⟨⌊lam * P * 2 ^ gridExp δ⌋, ?_, ?_⟩, hr0⟩
  · rw [roundDown_eq]; push_cast; field_simp
  · rw [abs_of_nonneg hr0]
    refine hrl.trans ?_
    have h1 : lam ≤ (lam.num : ℚ) := by
      have hd : (1 : ℚ) ≤ lam.den := by exact_mod_cast lam.den_pos
      have hn : (0 : ℚ) ≤ lam.num := by exact_mod_cast Rat.num_nonneg.mpr hl
      have := Rat.mul_den_eq_num lam
      nlinarith
    have h2 : (lam.num : ℚ) ≤ lam.num.natAbs := by
      rw [Nat.cast_natAbs]; exact_mod_cast le_abs_self lam.num
    push_cast
    linarith

theorem sizeQ_roundDown_odds_le {lam : ℚ} (hl : 0 ≤ lam) (m : ℕ) {k : ℕ} (y : Fin k → ℚ)
    (δ : ℚ) : sizeQ (roundDown (lam * ∏ i, ((CpolyQ m (y i))⁻¹) ^ 2) δ) ≤
      sizeQ lam + 2 * sizeQ δ + 10 := by
  have h := ((roundDown_odds_grid hl m y δ).1).sizeQ_le (by positivity)
  refine h.trans ?_
  unfold gsz
  have h1 := size_mul_le (lam.num.natAbs + 1) (2 ^ gridExp δ)
  have h2 := size_add_le lam.num.natAbs 1
  rw [size_one] at h2
  have h3 := size_two_pow (gridExp δ)
  have h4 := gridExp_le_sizeQ δ
  have h5 : Nat.size lam.num.natAbs ≤ sizeQ lam := by unfold sizeQ; omega
  omega

/-- **Bit length of the top ratio** (independent of the angles). -/
theorem sizeQ_topRatioQ_le {lam : ℚ} (hl : 0 ≤ lam) (D : ℕ) (θ : ℚ) {k : ℕ} (y : Fin k → ℚ) :
    sizeQ (topRatioQ lam D θ y) ≤ 2 * sizeQ lam + 4 * sizeQ θ + 37 := by
  rw [topRatioQ_eq]
  have hr := sizeQ_roundDown_odds_le hl (4 + 2 * gridExp (topTol D θ)) y (θ / 2)
  have hθ := sizeQ_div_le θ 2
  rw [sizeQ_two] at hθ
  have hmin : sizeQ (min lam (roundDown (lam * ∏ i,
      ((CpolyQ (4 + 2 * gridExp (topTol D θ)) (y i))⁻¹) ^ 2) (θ / 2))) ≤
      sizeQ lam + 2 * sizeQ θ + 16 := by
    rcases min_choice lam (roundDown (lam * ∏ i,
      ((CpolyQ (4 + 2 * gridExp (topTol D θ)) (y i))⁻¹) ^ 2) (θ / 2)) with h | h <;> rw [h] <;>
      omega
  have := sizeQ_add_le 1 (min lam (roundDown (lam * ∏ i,
      ((CpolyQ (4 + 2 * gridExp (topTol D θ)) (y i))⁻¹) ^ 2) (θ / 2)))
  rw [sizeQ_one] at this
  omega

/-- The time bound of the top ratio (`k` angles of size `≤ Sy`, `θ` of size `≤ Sth`, `λ ≥ 0` of
size `≤ Sl`, `D` the degree parameter). -/
def tTop (k D Sy Sth Sl : ℕ) : ℕ :=
  let Stol := Sth + Nat.size D + 6
  let M' := 2 * Stol + 10
  let SC := capP (2 * M') M' Sy
  let SP := k * (2 * SC + 4) + 2
  let Sr := Sl + 2 * Sth + 16
  ((Nat.size D + 1) + (Nat.size D + 8) ^ 2 + (Sth + Nat.size D + 7) ^ 2) +
    3 * (Stol + 5) ^ 2 + (2 * Stol + 8) ^ 2 + (Stol + 2 * Stol + 14) +
    k * (tPoly (2 * M') M' Sy + (SC + 3) ^ 2 + (2 * (SC + 2) + 1) ^ 2 +
      (2 * (k * (2 * SC + 4) + 2) + 1) ^ 2) +
    (Sl + SP + 1) ^ 2 + (Sth + 4) ^ 2 +
    (3 * (Sth + 3 + 5) ^ 2 + (2 * (Sth + 3 + 3) + 3) + (Sl + SP + Sth + 3 + 6) ^ 2 +
      (Sl + SP + Sth + 3 + 6) ^ 2 + (Sl + SP + Sth + 3 + 7) +
      (2 * (Sl + SP) + 2 * (Sth + 3) + 15) ^ 2) +
    (Sl + Sr + 1) ^ 2 + (Sl + Sr + 3) ^ 2

theorem topRatioQM_time_le {lam : ℚ} (hl0 : 0 ≤ lam) (D : ℕ) (θ : ℚ) {k : ℕ} (y : Fin k → ℚ)
    {Sy Sth Sl : ℕ} (hy : ∀ i, sizeQ (y i) ≤ Sy) (hθ : sizeQ θ ≤ Sth) (hl : sizeQ lam ≤ Sl) :
    (topRatioQM lam D θ y).time ≤ tTop k D Sy Sth Sl := by
  simp only [topRatioQM, time_bind', topTolM_val, gridExpM_val, mulN_v, addN_v, invSqProdM_val,
    mulQ_v, divQ_v, roundDownM_val, leQ_v]
  unfold tTop
  dsimp only
  have hStol : sizeQ (topTol D θ) ≤ Sth + Nat.size D + 6 := (sizeQ_topTol_le D θ).trans (by omega)
  have hg : gridExp (topTol D θ) ≤ Sth + Nat.size D + 6 + 3 := (gridExp_le_sizeQ _).trans (by omega)
  obtain ⟨M', hM'⟩ : ∃ x, x = 2 * (Sth + Nat.size D + 6) + 10 := ⟨_, rfl⟩
  have hMM : 4 + 2 * gridExp (topTol D θ) ≤ M' := by omega
  obtain ⟨SC, hSC⟩ : ∃ x, x = capP (2 * M') M' Sy := ⟨_, rfl⟩
  have pA : (topTolM D θ).time ≤ (Nat.size D + 1) + (Nat.size D + 8) ^ 2 +
      (Sth + Nat.size D + 7) ^ 2 := by
    have h1 := topTolM_time_le D θ
    have h2 : (sizeQ θ + Nat.size D + 7) ^ 2 ≤ (Sth + Nat.size D + 7) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    omega
  have pB : (gridExpM (topTol D θ)).time ≤ 3 * (Sth + Nat.size D + 6 + 5) ^ 2 :=
    (gridExpM_time_le _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
  have pC : (mulN 2 (gridExp (topTol D θ))).time ≤ (2 * (Sth + Nat.size D + 6) + 8) ^ 2 := by
    show (sizeN 2 + sizeN (gridExp (topTol D θ)) + 1) ^ 2 ≤ _
    have : sizeN (gridExp (topTol D θ)) ≤ gridExp (topTol D θ) := size_le_self _
    have h2 : sizeN 2 = 2 := by decide
    exact Nat.pow_le_pow_left (by omega) 2
  have pD : (addN 4 (2 * gridExp (topTol D θ))).time ≤
      (Sth + Nat.size D + 6) + 2 * (Sth + Nat.size D + 6) + 14 := by
    show sizeN 4 + sizeN (2 * gridExp (topTol D θ)) + 1 ≤ _
    have : sizeN (2 * gridExp (topTol D θ)) ≤ 2 * gridExp (topTol D θ) := size_le_self _
    have h4 : sizeN 4 = 3 := by decide
    omega
  have hCs : ∀ i, sizeQ (CpolyQ (4 + 2 * gridExp (topTol D θ)) (y i)) ≤ SC := by
    intro i
    have := sizeQ_poly_le (fun r => 2 * r) (4 + 2 * gridExp (topTol D θ)) (y i)
      (J := 2 * (4 + 2 * gridExp (topTol D θ))) (fun r hr => by omega)
    rw [← CpolyQM_val, polyM_val, hSC]
    exact this.trans (capP_mono (by omega) hMM (hy i))
  have hfac : ∀ i, sizeQ (((CpolyQ (4 + 2 * gridExp (topTol D θ)) (y i))⁻¹) ^ 2) ≤ 2 * SC + 4 := by
    intro i
    have h1 := sizeQ_inv_le (CpolyQ (4 + 2 * gridExp (topTol D θ)) (y i))
    have h2 := sizeQ_pow_le ((CpolyQ (4 + 2 * gridExp (topTol D θ)) (y i))⁻¹) 2
    have := hCs i
    omega
  have pF : (invSqProdM (4 + 2 * gridExp (topTol D θ)) y).time ≤
      k * (tPoly (2 * M') M' Sy + (SC + 3) ^ 2 + (2 * (SC + 2) + 1) ^ 2 +
        (2 * (k * (2 * SC + 4) + 2) + 1) ^ 2) := by
    unfold invSqProdM
    have := prodL_time_le (fun i => (do
        let c ← CpolyQM (4 + 2 * gridExp (topTol D θ)) (y i)
        let ci ← divQ 1 c
        mulQ ci ci : TimeM ℚ)) (List.finRange k) (S := 2 * SC + 4)
      (c := tPoly (2 * M') M' Sy + (SC + 3) ^ 2 + (2 * (SC + 2) + 1) ^ 2) (fun i _ => by
        simp only [time_bind', CpolyQM_val, divQ_v]
        have h1 : (CpolyQM (4 + 2 * gridExp (topTol D θ)) (y i)).time ≤ tPoly (2 * M') M' Sy :=
          (polyM_time_le (fun r => 2 * r) _ (y i) (J := 2 * (4 + 2 * gridExp (topTol D θ)))
            (fun r hr => by omega) (hy i)).trans (tPoly_mono (by omega) hMM le_rfl)
        have hc := hCs i
        have hci := sizeQ_div_le 1 (CpolyQ (4 + 2 * gridExp (topTol D θ)) (y i))
        rw [sizeQ_one] at hci
        have h2 : (divQ 1 (CpolyQ (4 + 2 * gridExp (topTol D θ)) (y i))).time ≤ (SC + 3) ^ 2 := by
          show (sizeQ 1 + sizeQ (CpolyQ (4 + 2 * gridExp (topTol D θ)) (y i)) + 1) ^ 2 ≤ _
          rw [sizeQ_one]
          exact Nat.pow_le_pow_left (by omega) 2
        have h3 : (mulQ (1 / CpolyQ (4 + 2 * gridExp (topTol D θ)) (y i))
            (1 / CpolyQ (4 + 2 * gridExp (topTol D θ)) (y i))).time ≤ (2 * (SC + 2) + 1) ^ 2 := by
          show (sizeQ (1 / CpolyQ (4 + 2 * gridExp (topTol D θ)) (y i)) +
            sizeQ (1 / CpolyQ (4 + 2 * gridExp (topTol D θ)) (y i)) + 1) ^ 2 ≤ _
          exact Nat.pow_le_pow_left (by omega) 2
        omega) (fun i _ => by
        simp only [val_bind', CpolyQM_val, divQ_v, mulQ_v]
        have := hfac i
        rwa [one_div, ← sq])
    rwa [List.length_finRange] at this
  have hPs : sizeQ (∏ i, ((CpolyQ (4 + 2 * gridExp (topTol D θ)) (y i))⁻¹) ^ 2) ≤
      k * (2 * SC + 4) + 2 := by
    rw [Fin.prod_univ_def]
    have := sizeQ_list_prod_le ((List.finRange k).map fun i =>
      ((CpolyQ (4 + 2 * gridExp (topTol D θ)) (y i))⁻¹) ^ 2) (S := 2 * SC + 4) (fun x hx => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx; exact hfac i)
    simpa using this
  obtain ⟨SP, hSP⟩ : ∃ x, x = k * (2 * SC + 4) + 2 := ⟨_, rfl⟩
  have hods := sizeQ_mul_le lam (∏ i, ((CpolyQ (4 + 2 * gridExp (topTol D θ)) (y i))⁻¹) ^ 2)
  have pG : (mulQ lam (∏ i, ((CpolyQ (4 + 2 * gridExp (topTol D θ)) (y i))⁻¹) ^ 2)).time ≤
      (Sl + SP + 1) ^ 2 := by
    show (sizeQ lam + sizeQ (∏ i, ((CpolyQ (4 + 2 * gridExp (topTol D θ)) (y i))⁻¹) ^ 2) + 1) ^ 2
      ≤ _
    exact Nat.pow_le_pow_left (by omega) 2
  have pH : (divQ θ 2).time ≤ (Sth + 4) ^ 2 := by
    show (sizeQ θ + sizeQ 2 + 1) ^ 2 ≤ _
    rw [sizeQ_two]; exact Nat.pow_le_pow_left (by omega) 2
  have hθ2 := sizeQ_div_le θ 2
  rw [sizeQ_two] at hθ2
  have pI := roundDownM_time_le (lam * ∏ i, ((CpolyQ (4 + 2 * gridExp (topTol D θ)) (y i))⁻¹) ^ 2)
    (θ / 2)
  have pI' : (roundDownM (lam * ∏ i, ((CpolyQ (4 + 2 * gridExp (topTol D θ)) (y i))⁻¹) ^ 2)
      (θ / 2)).time ≤ 3 * (Sth + 3 + 5) ^ 2 + (2 * (Sth + 3 + 3) + 3) +
      (Sl + SP + Sth + 3 + 6) ^ 2 + (Sl + SP + Sth + 3 + 6) ^ 2 + (Sl + SP + Sth + 3 + 7) +
      (2 * (Sl + SP) + 2 * (Sth + 3) + 15) ^ 2 := by
    refine pI.trans ?_
    have hx : sizeQ (lam * ∏ i, ((CpolyQ (4 + 2 * gridExp (topTol D θ)) (y i))⁻¹) ^ 2) ≤ Sl + SP := by
      omega
    have hd : sizeQ (θ / 2) ≤ Sth + 3 := by omega
    have e1 : (sizeQ (θ / 2) + 5) ^ 2 ≤ (Sth + 3 + 5) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have e2 : (sizeQ (lam * ∏ i, ((CpolyQ (4 + 2 * gridExp (topTol D θ)) (y i))⁻¹) ^ 2) +
        sizeQ (θ / 2) + 6) ^ 2 ≤ (Sl + SP + Sth + 3 + 6) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have e3 : (2 * sizeQ (lam * ∏ i, ((CpolyQ (4 + 2 * gridExp (topTol D θ)) (y i))⁻¹) ^ 2) +
        2 * sizeQ (θ / 2) + 15) ^ 2 ≤ (2 * (Sl + SP) + 2 * (Sth + 3) + 15) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    omega
  have hrs := sizeQ_roundDown_odds_le hl0 (4 + 2 * gridExp (topTol D θ)) y (θ / 2)
  have pJ : (hc_leQ lam (roundDown (lam * ∏ i, ((CpolyQ (4 + 2 * gridExp (topTol D θ)) (y i))⁻¹) ^ 2)
      (θ / 2))).time ≤ (Sl + (Sl + 2 * Sth + 16) + 1) ^ 2 := by
    show (sizeQ lam + sizeQ (roundDown (lam * ∏ i,
      ((CpolyQ (4 + 2 * gridExp (topTol D θ)) (y i))⁻¹) ^ 2) (θ / 2)) + 1) ^ 2 ≤ _
    exact Nat.pow_le_pow_left (by omega) 2
  have pK : (addQ 1 (if decide (lam ≤ roundDown (lam * ∏ i,
      ((CpolyQ (4 + 2 * gridExp (topTol D θ)) (y i))⁻¹) ^ 2) (θ / 2)) = true then lam
      else roundDown (lam * ∏ i, ((CpolyQ (4 + 2 * gridExp (topTol D θ)) (y i))⁻¹) ^ 2)
        (θ / 2))).time ≤ (Sl + (Sl + 2 * Sth + 16) + 3) ^ 2 := by
    show (sizeQ 1 + sizeQ (if decide (lam ≤ roundDown (lam * ∏ i,
      ((CpolyQ (4 + 2 * gridExp (topTol D θ)) (y i))⁻¹) ^ 2) (θ / 2)) = true then lam
      else roundDown (lam * ∏ i, ((CpolyQ (4 + 2 * gridExp (topTol D θ)) (y i))⁻¹) ^ 2)
        (θ / 2)) + 1) ^ 2 ≤ _
    rw [sizeQ_one]
    refine Nat.pow_le_pow_left ?_ 2
    split <;> omega
  subst hSP hSC hM'
  refine (Nat.add_le_add pA (Nat.add_le_add pB (Nat.add_le_add pC (Nat.add_le_add pD
    (Nat.add_le_add pF (Nat.add_le_add pG (Nat.add_le_add pH (Nat.add_le_add pI'
    (Nat.add_le_add pJ pK))))))))).trans ?_
  linarith

/-! ## `λ_c`, `b₀`, `F` and the top ratio at the critical activity -/

/-- `λ_c(d) = d^d/(d−1)^{d+1}`. -/
def lamQM (d : ℕ) : TimeM ℚ := do
  let dq ← castQ d
  let a ← powQ dq d
  let d1 ← subQ dq 1
  let b ← powQ d1 (d + 1)
  divQ a b

@[simp] theorem lamQM_val (d : ℕ) : (lamQM d).val = lamQ d := by
  simp only [lamQM, val_bind', castQ_v, powQ_val, subQ_v, divQ_v, lamQ]

/-- The size bound of `λ_c(d)`. -/
def SL (d : ℕ) : ℕ := (d + 1) * (3 * Nat.size d + 8) + 4

theorem sizeQ_sub_one_le (d : ℕ) : sizeQ ((d : ℚ) - 1) ≤ 2 * Nat.size d + 7 := by
  have := sizeQ_sub_le (d : ℚ) 1
  rw [sizeQ_natCast, sizeQ_one] at this
  omega

theorem sizeQ_lamQ_le (d : ℕ) : sizeQ (lamQ d) ≤ SL d := by
  unfold lamQ SL
  have h1 := sizeQ_div_le ((d : ℚ) ^ d) (((d : ℚ) - 1) ^ (d + 1))
  have h2 := sizeQ_pow_le (d : ℚ) d
  have h3 := sizeQ_pow_le ((d : ℚ) - 1) (d + 1)
  have h4 := sizeQ_natCast d
  have h5 := sizeQ_sub_one_le d
  have h6 : d * sizeQ (d : ℚ) ≤ d * (Nat.size d + 1) := Nat.mul_le_mul_left _ (by omega)
  have h7 : (d + 1) * sizeQ ((d : ℚ) - 1) ≤ (d + 1) * (2 * Nat.size d + 7) :=
    Nat.mul_le_mul_left _ h5
  nlinarith

/-- The time bound of `λ_c(d)`. -/
def tLam (d : ℕ) : ℕ :=
  (Nat.size d + 1) + d * ((d + 1) * (Nat.size d + 1) + 3) ^ 2 + (Nat.size d + 5) ^ 2 +
    (d + 1) * ((d + 2) * (2 * Nat.size d + 7) + 3) ^ 2 + (2 * SL d + 1) ^ 2

theorem lamQM_time_le (d : ℕ) : (lamQM d).time ≤ tLam d := by
  simp only [lamQM, time_bind', castQ_v, powQ_val, subQ_v]
  have h1 : (castQ d).time ≤ Nat.size d + 1 := le_of_eq rfl
  have h2 : (powQ (d : ℚ) d).time ≤ d * ((d + 1) * (Nat.size d + 1) + 3) ^ 2 := by
    have := powQ_time (d : ℚ) d
    rwa [sizeQ_natCast] at this
  have h3 : (subQ (d : ℚ) 1).time ≤ (Nat.size d + 5) ^ 2 := by
    show (sizeQ (d : ℚ) + sizeQ 1 + 1) ^ 2 ≤ _
    rw [sizeQ_natCast, sizeQ_one]; exact Nat.pow_le_pow_left (by omega) 2
  have h4 : (powQ ((d : ℚ) - 1) (d + 1)).time ≤ (d + 1) * ((d + 2) * (2 * Nat.size d + 7) + 3) ^ 2 :=
    (powQ_time _ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (by have := sizeQ_sub_one_le d; nlinarith) 2))
  have h5 : (divQ ((d : ℚ) ^ d) (((d : ℚ) - 1) ^ (d + 1))).time ≤ (2 * SL d + 1) ^ 2 := by
    show (sizeQ ((d : ℚ) ^ d) + sizeQ (((d : ℚ) - 1) ^ (d + 1)) + 1) ^ 2 ≤ _
    have e2 := sizeQ_pow_le (d : ℚ) d
    have e3 := sizeQ_pow_le ((d : ℚ) - 1) (d + 1)
    have e4 := sizeQ_natCast d
    have e5 := sizeQ_sub_one_le d
    have e6 : d * sizeQ (d : ℚ) ≤ d * (Nat.size d + 1) := Nat.mul_le_mul_left _ (by omega)
    have e7 : (d + 1) * sizeQ ((d : ℚ) - 1) ≤ (d + 1) * (2 * Nat.size d + 7) :=
      Nat.mul_le_mul_left _ e5
    refine Nat.pow_le_pow_left ?_ 2
    unfold SL
    nlinarith
  unfold tLam
  omega

/-- **`b₀`** (`b0Q`): the dyadic lower approximation of `√λ_c` within `tol`. -/
def b0QM (d : ℕ) (tol : ℚ) : TimeM ℚ := do
  let l ← lamQM d
  lowerSqrtM l tol

@[simp] theorem b0QM_val (d : ℕ) (tol : ℚ) : (b0QM d tol).val = b0Q d tol := by
  simp only [b0QM, val_bind', lamQM_val, lowerSqrtM_val, b0Q]

theorem b0QM_time_le (d : ℕ) (tol : ℚ) :
    (b0QM d tol).time ≤ tLam d + tLowerSqrt (SL d + sizeQ tol) := by
  simp only [b0QM, time_bind', lamQM_val]
  have := lamQM_time_le d
  have := (lowerSqrtM_time_le (lamQ d) tol).trans
    (tLowerSqrt_mono (X' := SL d + sizeQ tol) (by have := sizeQ_lamQ_le d; omega))
  omega

theorem sizeQ_b0Q_le (d : ℕ) (tol : ℚ) : sizeQ (b0Q d tol) ≤ SL d + 3 * sizeQ tol + 17 := by
  have := sizeQ_lowerSqrt_le (lamQ d) tol
  have := sizeQ_lamQ_le d
  unfold b0Q; omega

/-- `F` at the critical activity (`evalF`). -/
def evalFM (d : ℕ) (τ : ℚ) (q : Fin d → ℚ) : TimeM ℚ := do
  let l ← lamQM d
  evalFQM l τ q

@[simp] theorem evalFM_val (d : ℕ) (τ : ℚ) (q : Fin d → ℚ) : (evalFM d τ q).val = evalF d τ q := by
  simp only [evalFM, val_bind', lamQM_val, evalFQM_val, evalF]

theorem evalFM_time_le (d : ℕ) (τ : ℚ) (q : Fin d → ℚ) {Sq St : ℕ}
    (hq : ∀ i, sizeQ (q i) ≤ Sq) (hτ : sizeQ τ ≤ St) :
    (evalFM d τ q).time ≤ tLam d + tEvalF d Sq St (SL d) := by
  simp only [evalFM, time_bind', lamQM_val]
  have := lamQM_time_le d
  have := evalFQM_time_le (lamQ d) τ q hq hτ (sizeQ_lamQ_le d)
  omega

/-- The top ratio at the critical activity (`topRatio`, `Δ = d + 1`). -/
def topRatioM (d : ℕ) (θ : ℚ) {k : ℕ} (y : Fin k → ℚ) : TimeM ℚ := do
  let l ← lamQM d
  topRatioQM l (d + 1) θ y

@[simp] theorem topRatioM_val (d : ℕ) (θ : ℚ) {k : ℕ} (y : Fin k → ℚ) :
    (topRatioM d θ y).val = topRatio d θ y := by
  simp only [topRatioM, val_bind', lamQM_val, topRatioQM_val, topRatio]

theorem topRatioM_time_le {d : ℕ} (hd : 2 ≤ d) (θ : ℚ) {k : ℕ} (y : Fin k → ℚ) {Sy Sth : ℕ}
    (hy : ∀ i, sizeQ (y i) ≤ Sy) (hθ : sizeQ θ ≤ Sth) :
    (topRatioM d θ y).time ≤ tLam d + tTop k (d + 1) Sy Sth (SL d) := by
  simp only [topRatioM, time_bind', lamQM_val]
  have := lamQM_time_le d
  have := topRatioQM_time_le (lamQ_nonneg hd) (d + 1) θ y hy hθ (sizeQ_lamQ_le d)
  omega

theorem sizeQ_topRatio_le {d : ℕ} (hd : 2 ≤ d) (θ : ℚ) {k : ℕ} (y : Fin k → ℚ) :
    sizeQ (topRatio d θ y) ≤ 2 * SL d + 4 * sizeQ θ + 37 := by
  have := sizeQ_topRatioQ_le (lamQ_nonneg hd) (d + 1) θ y
  have := sizeQ_lamQ_le d
  unfold topRatio; omega

end CriticalCounting.Walks.Cost
