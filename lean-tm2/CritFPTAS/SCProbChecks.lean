import CritFPTAS.SCProbMart
import CritFPTAS.SCProbMaximal
import CritFPTAS.SCProbDV
import CritFPTAS.SCProbTele
import CritFPTAS.SCProbTilt
import CritFPTAS.AHPow

/-!
# SCPROB consumer / composition checks (proved; library module)

Design: `formalization/reports/SCPROB-design.md` §7 (v0 checks) and §11.4 (statement review
2026-12-23: adopted reviewer checks).  Each check instantiates a node of the bundle on the concrete
consumer form named in SPINCORE-SIMPLIFIED (§3.3–§3.4) or in the cited proof file.

* Author's checks (v0 scratch `scratch/snprob/ConsumerCheck.lean`): `b29_check` ((B29)),
  `rd9_check` (RD9, with `CritFPTAS.AH.expect_one_add_rpow_le`), `j10_check` ((J10)), `p10_check`
  ((P10)), `q5_check` ((Q5)), `y3_check` ((Y3)), `u4_check` ((U4)), `bilin_of_norms` and
  `n9_check` ((N9); updated to the v1 row-dependent `tilt_core`).
* Reviewer's checks (`scratch/snprobrev/Review.lean`, adopted verbatim): `s1_check` (Lemma S1),
  `b29_cs_check` ((B29) with Cauchy–Schwarz), `n11_check` ((N11), self-bounding case),
  `s16_check` ((S16)/(R3)), `i8_check` ((I8)/(R4)), `n13_check` ((N13)), `n16_check` ((N16)),
  `u2_check` ((U2)), `rd14_check` (RD14).

The remaining checks requested by the review ((N9′), the record version, (B22), (Y6), (N14), (R4),
(N11) centered case, and the v0 `tilt_core` as a corollary) are frozen open nodes in
`SCProbNodes.lean` (design report §12).
-/

open Finset CritFPTAS.SCProb
open CriticalCounting.HardCore.Walk.Entropy (IsKernel ex ex_mono ex_const ex_nonneg ex_congr)

namespace CritFPTAS.SCProb.Check


/-! ### (B29): MART/AZUMA-W on the slot form `L_j = Σ_x (1 − d 1{J_j=x}) l_{jx}`, `B_j = d Σ_x |l_{jx}|`,
uniform slot, predictable coefficients; output: `E exp(2p Σ L − 2p² Σ B²) ≤ 1`. -/
theorem b29_check {d : ℕ} (hd : 0 < d) (l : List (Fin d) → Fin d → ℝ) (p : ℝ) (n : ℕ) :
    ex (fun _ _ => ((d : ℝ))⁻¹) n []
      (fun v => Real.exp (pathSum (fun v a =>
        2 * p * (∑ x, (1 - (d : ℝ) * (if a = x then 1 else 0)) * l v x) -
          2 * p ^ 2 * ((d : ℝ) * ∑ x, |l v x|) ^ 2) v)) ≤ 1 := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hκ : IsKernel (fun (_ : List (Fin d)) (_ : Fin d) => ((d : ℝ))⁻¹) :=
    ⟨fun _ _ => by positivity, fun _ => by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hdpos.ne']⟩
  have hcent : ∀ u : List (Fin d), u.length < n →
      ∑ a, ((d : ℝ))⁻¹ * (∑ x, (1 - (d : ℝ) * (if a = x then 1 else 0)) * l ([] ++ u) x) = 0 := by
    intro u _
    rw [← mul_sum, sum_comm]
    simp only [← sum_mul, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, ← mul_sum]
    simp
  have hbd : ∀ u : List (Fin d), u.length < n → ∀ a,
      |∑ x, (1 - (d : ℝ) * (if a = x then 1 else 0)) * l ([] ++ u) x| ≤
        (d : ℝ) * ∑ x, |l ([] ++ u) x| := by
    intro u _ a
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have h := azumaW hκ (fun v a => ∑ x, (1 - (d : ℝ) * (if a = x then 1 else 0)) * l v x)
    (fun v => (d : ℝ) * ∑ x, |l v x|) (2 * p) n [] hcent hbd
  simp only [pathSum_nil, Real.exp_zero] at h
  convert h using 4
  ring

/-! ### RD9: MART with the per-factor step `AH.expect_one_add_rpow_le` (formal R10): a centered
complex increment `w` gives `E ∏ |1+w_j|^p e^{−A_j} ≤ 1` with the predictable compensator
`A_j = C Σ_a κ (|w|² + |w|^p)`. -/
theorem rd9_check {α : Type} [Fintype α] (κ : List α → α → ℝ) (hκ : IsKernel κ)
    (w : List α → α → ℂ) (hcent : ∀ v, ∑ a, (κ v a : ℂ) * w v a = 0) (p : ℝ) (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ex κ n [] (pathProd fun v a => ‖1 + w v a‖ ^ p *
        Real.exp (-(C * ∑ b, κ v b * (‖w v b‖ ^ (2 : ℝ) + ‖w v b‖ ^ p)))) ≤ 1 := by
  obtain ⟨C, hC, hR10⟩ := CritFPTAS.AH.expect_one_add_rpow_le p hp
  refine ⟨C, hC, fun n => ?_⟩
  refine mart_root hκ (fun v a => ‖1 + w v a‖ ^ p)
    (fun v => C * ∑ b, κ v b * (‖w v b‖ ^ (2 : ℝ) + ‖w v b‖ ^ p))
    (fun v a => Real.rpow_nonneg (norm_nonneg _) _) n fun v _ => ?_
  have := hR10 (κ v) (hκ.nonneg v) (hκ.sum_one v) (w v)
  rw [hcent v, norm_zero, mul_zero, zero_add] at this
  exact this

/-! ### (J10): OST-L2 with a stopping rule: `E (S_σ)² ≤ E Σ X_j²`. -/
theorem j10_check {α : Type} [Fintype α] (κ : List α → α → ℝ) (hκ : IsKernel κ)
    (X : List α → α → ℝ) (stopped : List α → Prop) [DecidablePred stopped] (n : ℕ)
    (hcent : ∀ v, ∑ a, κ v a * X v a = 0) :
    ex κ n [] (fun v => pathSum (fun v a => (if stopped v then 0 else 1) * X v a) v ^ 2) ≤
      ex κ n [] (pathSum fun v a => X v a ^ 2) := by
  have h := ost_l2_stop hκ X (fun v => if stopped v then 0 else 1)
    (fun v => by split_ifs <;> norm_num) (fun v => by split_ifs <;> norm_num) n []
    (fun u _ => hcent _)
  simpa using h

/-! ### (P10): MAXIMAL in the analyst's orientation `sup_j (Q*)^j Q^j` for a doubly stochastic `Q`
(apply `maximal` to `A = Qᵀ`). -/
theorem p10_check {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (Q : Matrix V V ℝ)
    (hQ0 : ∀ i j, 0 ≤ Q i j) (hrow : ∀ i, ∑ j, Q i j = 1) (hcol : ∀ j, ∑ i, Q i j = 1)
    {s : ℝ} (hs : 1 < s) (h : V → ℝ) (hh : ∀ v, 0 ≤ h v) (K : ℕ) :
    ∑ v, ((range (K + 1)).sup' nonempty_range_add_one
        (fun k => ((Q.transpose ^ k * Q ^ k).mulVec h) v)) ^ s ≤
      (s / (s - 1)) ^ s * ∑ v, h v ^ s := by
  have := maximal Q.transpose (fun i j => hQ0 j i) (fun i => hcol i) (fun j => hrow j) hs h hh K
  simpa [Matrix.transpose_transpose] using this

/-! ### (Q5): MAXIMAL for a symmetric stochastic `P₀`, even times `P₀^{2k}`. -/
theorem q5_check {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (P : Matrix V V ℝ)
    (hP0 : ∀ i j, 0 ≤ P i j) (hsymm : P.transpose = P) (hrow : ∀ i, ∑ j, P i j = 1)
    {s : ℝ} (hs : 1 < s) (h : V → ℝ) (hh : ∀ v, 0 ≤ h v) (K : ℕ) :
    ∑ v, ((range (K + 1)).sup' nonempty_range_add_one
        (fun k => ((P ^ (2 * k)).mulVec h) v)) ^ s ≤ (s / (s - 1)) ^ s * ∑ v, h v ^ s := by
  have hcol : ∀ j, ∑ i, P i j = 1 := fun j => by
    have := hrow j; rw [← hsymm] at this; simpa [Matrix.transpose_apply] using this
  have := maximal P hP0 hrow hcol hs h hh K
  simpa [hsymm, two_mul, pow_add] using this

/-! ### (Y3): the KL step `E_{π_G}[(dπ_H/dπ_G)^h] ≥ exp((h−1) KL(π_H‖π_G))` (log form). -/
theorem y3_check {Ω : Type} [Fintype Ω] (πG πH : Ω → ℝ) (hG : ∀ ω, 0 < πG ω)
    (hH : ∀ ω, 0 ≤ πH ω) (hH1 : ∑ ω, πH ω = 1) {h : ℝ} (hh : 1 ≤ h) :
    (h - 1) * kl πH πG ≤ Real.log (∑ ω, πG ω * (πH ω / πG ω) ^ h) := by
  have := renyi_ge πG (fun ω => πH ω / πG ω) (fun ω => (hG ω).le)
    (fun ω => div_nonneg (hH ω) (hG ω).le)
    (by rw [← hH1]; exact sum_congr rfl fun ω _ => by field_simp [(hG ω).ne']) hh
  convert this using 2
  simp only [kl]
  exact sum_congr rfl fun ω _ => by field_simp [(hG ω).ne']

/-! ### (U4) with complex coefficients: `U(ρ) = U(ℓ) + Σ_{r<R} (1[ρ≤r] − 1[ℓ≤r])(U(r) − U(r+1))`. -/
theorem u4_check (U : ℕ → ℂ) {ρ ℓ R : ℕ} (hρ : ρ ≤ R) (hℓ : ℓ ≤ R) :
    U ρ = U ℓ + ∑ r ∈ range R,
      ((if ρ ≤ r then (1 : ℂ) else 0) - (if ℓ ≤ r then 1 else 0)) * (U r - U (r + 1)) := by
  rw [telescope U hρ hℓ]
  congr 1
  exact sum_congr rfl fun r _ => by split_ifs <;> ring

/-! ### (N9): TILT-CORE from operator-norm bounds `‖L_Jᵀ x‖ ≤ ℓ‖x‖`, `‖B_Jᵀ x‖ ≤ b‖x‖`
(the bilinear hypothesis `hnorm` with `κ = ℓ b`, by Cauchy–Schwarz). -/
theorem bilin_of_norms {ι Z : Type*} [Fintype Z] (J : Finset ι) (L B : ι → Z → ℝ) {ℓ b : ℝ}
    (hℓ : 0 ≤ ℓ) (hb : 0 ≤ b)
    (hLn : ∀ x : ι → ℝ, ∑ z, (∑ i ∈ J, x i * L i z) ^ 2 ≤ ℓ ^ 2 * ∑ i ∈ J, x i ^ 2)
    (hBn : ∀ x : ι → ℝ, ∑ z, (∑ j ∈ J, B j z * x j) ^ 2 ≤ b ^ 2 * ∑ i ∈ J, x i ^ 2)
    (x : ι → ℝ) :
    ∑ i ∈ J, ∑ j ∈ J, x i * (∑ z, L i z * B j z) * x j ≤ ℓ * b * ∑ i ∈ J, x i ^ 2 := by
  have e : ∑ i ∈ J, ∑ j ∈ J, x i * (∑ z, L i z * B j z) * x j =
      ∑ z, (∑ i ∈ J, x i * L i z) * (∑ j ∈ J, B j z * x j) := by
    calc ∑ i ∈ J, ∑ j ∈ J, x i * (∑ z, L i z * B j z) * x j
        = ∑ i ∈ J, ∑ z, ∑ j ∈ J, x i * L i z * (B j z * x j) := by
          refine sum_congr rfl fun i _ => ?_
          simp only [mul_sum, sum_mul]
          rw [sum_comm]
          exact sum_congr rfl fun z _ => sum_congr rfl fun j _ => by ring
      _ = ∑ z, ∑ i ∈ J, ∑ j ∈ J, x i * L i z * (B j z * x j) := sum_comm
      _ = ∑ z, (∑ i ∈ J, x i * L i z) * (∑ j ∈ J, B j z * x j) := by
          refine sum_congr rfl fun z _ => ?_
          rw [sum_mul_sum]
  rw [e]
  set N := ∑ i ∈ J, x i ^ 2
  have hN : 0 ≤ N := sum_nonneg fun i _ => sq_nonneg _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset Z) (fun z => ∑ i ∈ J, x i * L i z)
    (fun z => ∑ j ∈ J, B j z * x j)
  have h2 : (∑ z, (∑ i ∈ J, x i * L i z) ^ 2) * (∑ z, (∑ j ∈ J, B j z * x j) ^ 2) ≤
      (ℓ ^ 2 * N) * (b ^ 2 * N) :=
    mul_le_mul (hLn x) (hBn x) (sum_nonneg fun z _ => sq_nonneg _) (by positivity)
  have hC : 0 ≤ ℓ * b * N := by positivity
  nlinarith [sq_nonneg (∑ z, (∑ i ∈ J, x i * L i z) * (∑ j ∈ J, B j z * x j) + ℓ * b * N)]

/-- (N9) composition: TILT-CORE (v1, row-dependent `ε_i`) with the norm bounds of (N8)/(N6) in place
of `hnorm`. -/
theorem n9_check {Z ι : Type*} [Fintype Z] [DecidableEq Z]
    (μ : (Z → Bool) → ℝ) (hμ : ∀ σ, 0 ≤ μ σ) (hμ1 : ∑ σ, μ σ = 1)
    (ν : (Z → Bool) → ℝ) (hν : ∀ σ, 0 ≤ ν σ) (hν1 : ∑ σ, ν σ = 1)
    (hac : ∀ σ, μ σ = 0 → ν σ = 0) (J : Finset ι)
    (S ξ : ι → (Z → Bool) → ℝ) (c : ι → Z → (Z → Bool) → ℝ) (L B : ι → Z → ℝ)
    (hL : ∀ i z, 0 ≤ L i z) (hB : ∀ i z, 0 ≤ B i z) (ε : ι → ℝ) {ℓ b : ℝ} (hℓ : 0 ≤ ℓ) (hb : 0 ≤ b)
    (hrep : ∀ i ∈ J, ∀ σ, 0 < μ σ → S i σ = ∑ z, c i z σ * hbRes μ z σ + ξ i σ)
    (homit : ∀ i ∈ J, ∀ z σ, c i z (flipAt σ z) = c i z σ)
    (hc : ∀ i ∈ J, ∀ z σ, 0 < μ σ → |c i z σ| ≤ L i z)
    (hξ : ∀ i ∈ J, ∀ σ, 0 < μ σ → |ξ i σ| ≤ ε i)
    (hflip : ∀ i ∈ J, ∀ z σ, 0 < μ σ → 0 < μ (flipAt σ z) → |S i σ - S i (flipAt σ z)| ≤ B i z)
    (hLn : ∀ x : ι → ℝ, ∑ z, (∑ i ∈ J, x i * L i z) ^ 2 ≤ ℓ ^ 2 * ∑ i ∈ J, x i ^ 2)
    (hBn : ∀ x : ι → ℝ, ∑ z, (∑ j ∈ J, B j z * x j) ^ 2 ≤ b ^ 2 * ∑ i ∈ J, x i ^ 2) :
    ∑ σ, ν σ * sqSum J S σ ≤
      2 * ((∑ i ∈ J, ∑ z, L i z * B i z) + ∑ i ∈ J, ε i ^ 2) + 8 * (ℓ * b) * kl ν μ :=
  tilt_core μ hμ hμ1 ν hν hν1 hac J S ξ c L B hL hB ε (mul_nonneg hℓ hb) hrep homit hc hξ hflip
    (fun x _ => bilin_of_norms J L B hℓ hb hLn hBn x)

/-! ## Adopted reviewer checks (statement review 2026-12-23) -/


/-! ### Lemma S1, left inequality: `(h−1) Σ (E[L ε_i])²/2 ≤ log E L^h` (renyi_ge ∘ kl_rademacher). -/
theorem s1_check {n : ℕ} (L : (Fin n → Bool) → ℝ) (hL : ∀ x, 0 ≤ L x)
    (hL1 : ∑ x, (2 : ℝ)⁻¹ ^ n * L x = 1) {h : ℝ} (hh : 1 ≤ h) :
    (h - 1) * ∑ i, (∑ x, (2 : ℝ)⁻¹ ^ n * L x * sgn (x i)) ^ 2 / 2 ≤
      Real.log (∑ x, (2 : ℝ)⁻¹ ^ n * L x ^ h) := by
  have h1 := renyi_ge (fun _ => (2 : ℝ)⁻¹ ^ n) L (fun _ => by positivity) hL hL1 hh
  have h2 := kl_rademacher L hL hL1
  have : 0 ≤ h - 1 := by linarith
  exact (mul_le_mul_of_nonneg_left h2 this).trans h1

/-! ### (B29) full composition: azumaW + Cauchy–Schwarz (`ex_sq_mul_le`):
`(E[V e^{pΣX}])² ≤ E[V² e^{2p²ΣB²}]`. -/
theorem b29_cs_check {α : Type} [Fintype α] (κ : List α → α → ℝ) (hκ : IsKernel κ)
    (X : List α → α → ℝ) (B : List α → ℝ) (V : List α → ℝ) (p : ℝ) (n : ℕ)
    (hcent : ∀ u : List α, u.length < n → ∑ a, κ ([] ++ u) a * X ([] ++ u) a = 0)
    (hbd : ∀ u : List α, u.length < n → ∀ a, |X ([] ++ u) a| ≤ B ([] ++ u)) :
    ex κ n [] (fun v => V v * Real.exp (p * pathSum X v)) ^ 2 ≤
      ex κ n [] (fun v => V v ^ 2 * Real.exp (2 * p ^ 2 * pathSum (fun v _ => B v ^ 2) v)) := by
  set Q : List α → ℝ := pathSum (fun v _ => B v ^ 2) with hQ
  have hA := azumaW hκ X B (2 * p) n [] hcent hbd
  simp only [pathSum_nil, Real.exp_zero] at hA
  have e : ∀ v, pathSum (fun v a => 2 * p * X v a - (2 * p) ^ 2 * B v ^ 2 / 2) v =
      2 * (p * pathSum X v - p ^ 2 * Q v) := by
    intro v
    induction v using List.reverseRecOn with
    | nil => simp [hQ]
    | append_singleton v a ih => simp only [hQ, pathSum_concat] at ih ⊢; rw [ih]; ring
  have hcs := ex_sq_mul_le hκ n [] (fun v => V v * Real.exp (p ^ 2 * Q v))
    (fun v => Real.exp (p * pathSum X v - p ^ 2 * Q v))
  have e1 : (fun v => V v * Real.exp (p ^ 2 * Q v) * Real.exp (p * pathSum X v - p ^ 2 * Q v)) =
      fun v => V v * Real.exp (p * pathSum X v) := by
    funext v; rw [mul_assoc, ← Real.exp_add]; ring_nf
  have e2 : (fun v => (V v * Real.exp (p ^ 2 * Q v)) ^ 2) =
      fun v => V v ^ 2 * Real.exp (2 * p ^ 2 * Q v) := by
    funext v; rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
  have e3 : (fun v => Real.exp (p * pathSum X v - p ^ 2 * Q v) ^ 2) =
      fun v => Real.exp (pathSum (fun v a => 2 * p * X v a - (2 * p) ^ 2 * B v ^ 2 / 2) v) := by
    funext v; rw [e, ← Real.exp_nat_mul]; ring_nf
  rw [e1, e2, e3] at hcs
  have h0 : 0 ≤ ex κ n [] (fun v => V v ^ 2 * Real.exp (2 * p ^ 2 * Q v)) :=
    ex_nonneg hκ n [] fun u _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  calc _ ≤ _ := hcs
    _ ≤ ex κ n [] (fun v => V v ^ 2 * Real.exp (2 * p ^ 2 * Q v)) * 1 :=
        mul_le_mul_of_nonneg_left hA h0
    _ = _ := mul_one _

/-! ### (N11) Herbst, self-bounding case: `κ₀ = 0`, `κ₁ s ≤ 1/2`, `F ≥ 0` ⇒ `H(s) ≤ 2 s E F`. -/
theorem n11_check {Ω : Type} [Fintype Ω] (pr F : Ω → ℝ) (hpr : ∀ ω, 0 ≤ pr ω)
    (hpr1 : ∑ ω, pr ω = 1) (hF : ∀ ω, 0 ≤ F ω) {κ₁ s₀ : ℝ} (hκ₁ : 0 ≤ κ₁) (hs₀ : 0 < s₀)
    (hent : ∀ s, 0 < s → s ≤ s₀ →
      ∑ ω, pr ω * (s * F ω * Real.exp (s * F ω)) -
          (∑ ω, pr ω * Real.exp (s * F ω)) * Real.log (∑ ω, pr ω * Real.exp (s * F ω)) ≤
        s ^ 2 * (κ₁ * ∑ ω, pr ω * (F ω * Real.exp (s * F ω))))
    {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ s₀) (hsmall : κ₁ * s ≤ 1 / 2) :
    Real.log (∑ ω, pr ω * Real.exp (s * F ω)) ≤ 2 * s * ∑ ω, pr ω * F ω := by
  have h := herbst pr F hpr hpr1 (κ₀ := 0) le_rfl hκ₁ hs₀
    (fun s h1 h2 => by simpa using hent s h1 h2) hs0 hs
  have hEF : 0 ≤ ∑ ω, pr ω * F ω := sum_nonneg fun ω _ => mul_nonneg (hpr ω) (hF ω)
  rcases le_or_gt (Real.log (∑ ω, pr ω * Real.exp (s * F ω))) 0 with hneg | hpos
  · nlinarith
  · nlinarith

/-! ### (S16)/(R3): azuma_doob at both signs gives the absolute exponential moment. -/
theorem s16_check {α : Type} [Fintype α] (κ : List α → α → ℝ) (hκ : IsKernel κ)
    (F : List α → ℝ) (N : ℕ) (c : ℕ → ℝ) (l : ℝ) (hl : 0 ≤ l)
    (hinc : ∀ v : List α, v.length < N → ∀ a,
      |ex κ (N - (v.length + 1)) (v ++ [a]) F - ex κ (N - v.length) v F| ≤ c v.length) :
    ex κ N [] (fun v => Real.exp (l * |F v - ex κ N [] F|)) ≤
      2 * Real.exp (l ^ 2 * (∑ i ∈ range N, c i ^ 2) / 2) := by
  have h1 := azuma_doob hκ F N c l hinc
  have h2 := azuma_doob hκ F N c (-l) hinc
  rw [neg_sq] at h2
  set m := ex κ N [] F
  have hle : ex κ N [] (fun v => Real.exp (l * |F v - m|)) ≤
      ex κ N [] (fun v => Real.exp (l * (F v - m)) + Real.exp (-l * (F v - m))) := by
    refine ex_mono hκ N [] fun u _ => ?_
    set x := F ([] ++ u) - m
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-l * x)]
    · rw [abs_of_nonpos hx, show l * -x = -l * x by ring]; linarith [Real.exp_pos (l * x)]
  rw [ex_add_fun] at hle
  linarith

/-! ### (I8)/(R4): mcdiarmid at both signs. -/
theorem i8_check {α : Type} [Fintype α] {n : ℕ} (p : Fin n → α → ℝ) (hp : ∀ i a, 0 ≤ p i a)
    (hp1 : ∀ i, ∑ a, p i a = 1) (f : (Fin n → α) → ℝ) (c : Fin n → ℝ)
    (hf : ∀ x i a, |f (Function.update x i a) - f x| ≤ c i) (l : ℝ) :
    Real.log (∑ x, (∏ i, p i (x i)) * Real.exp (l * (f x - ∑ y, (∏ i, p i (y i)) * f y))) ≤
        l ^ 2 * (∑ i, c i ^ 2) / 2 ∧
      Real.log (∑ x, (∏ i, p i (x i)) * Real.exp (-l * (f x - ∑ y, (∏ i, p i (y i)) * f y))) ≤
        l ^ 2 * (∑ i, c i ^ 2) / 2 := by
  have hpos : ∀ l', 0 < ∑ x, (∏ i, p i (x i)) * Real.exp (l' * (f x - ∑ y, (∏ i, p i (y i)) * f y)) := by
    intro l'
    have hW : ∑ x : Fin n → α, ∏ i, p i (x i) = 1 := by
      rw [← Fintype.prod_sum (fun i a => p i a)]; simp [hp1]
    obtain ⟨x, hx⟩ : ∃ x : Fin n → α, 0 < ∏ i, p i (x i) := by
      by_contra hcon; push_neg at hcon
      have : ∑ x : Fin n → α, ∏ i, p i (x i) = 0 :=
        sum_eq_zero fun x _ => le_antisymm (hcon x) (prod_nonneg fun i _ => hp _ _)
      linarith
    exact lt_of_lt_of_le (mul_pos hx (Real.exp_pos _))
      (single_le_sum (f := fun y : Fin n → α =>
          (∏ i, p i (y i)) * Real.exp (l' * (f y - ∑ y, (∏ i, p i (y i)) * f y)))
        (fun y _ => mul_nonneg (prod_nonneg fun i _ => hp _ _) (Real.exp_pos _).le)
        (mem_univ x))
  constructor
  · rw [Real.log_le_iff_le_exp (hpos l)]; exact mcdiarmid p hp hp1 f c hf l
  · rw [Real.log_le_iff_le_exp (hpos (-l))]
    have := mcdiarmid p hp hp1 f c hf (-l); rwa [neg_sq] at this

/-! ### (N13): entropy of a record bounded by comparison with unnormalized weights (`dv_gibbs`, F = 0). -/
theorem n13_check {ρ : Type} [Fintype ρ] (p w : ρ → ℝ) (hp : ∀ r, 0 ≤ p r) (hp1 : ∑ r, p r = 1)
    (hw : ∀ r, 0 < w r) :
    -∑ r, p r * Real.log (p r) ≤ Real.log (∑ r, w r) + ∑ r, p r * (-Real.log (w r)) := by
  have h := dv_gibbs p w (fun _ => 0) hp hp1 (fun r => (hw r).le)
    (fun r h => absurd h (hw r).ne')
  simp only [mul_zero, sum_const_zero, Real.exp_zero, mul_one] at h
  have e : kl p w = ∑ r, p r * Real.log (p r) - ∑ r, p r * Real.log (w r) := by
    simp only [kl, ← sum_sub_distrib]
    refine sum_congr rfl fun r _ => ?_
    rcases (hp r).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · rw [Real.log_div hpos.ne' (hw r).ne']; ring
  rw [e] at h
  have : ∑ r, p r * (-Real.log (w r)) = -∑ r, p r * Real.log (w r) := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun r _ => by ring
  linarith

/-! ### (N16) with the source's definitions of `A_i(r)`, `E_i(r)`, `B_i`, `ρ_i = min(R,H,F)`. -/
theorem n16_check (t : ℕ → ℝ) (p : ℝ) {ℓ R H F : ℕ} (hℓ : ℓ ≤ R) :
    let D := fun r => t r - t (r + 1)
    let A := fun r => ((if ℓ ≤ r then (1 : ℝ) else 0) - (if H ≤ r then 1 else 0)) * D r
    let E := fun r => -((if F ≤ r ∧ r < H then (1 : ℝ) else 0) * D r)
    p - t (min R (min H F)) = (p - t ℓ) + ∑ r ∈ range R, (A r + E r) := by
  intro D A E
  rw [telescope_gate t p hℓ]
  congr 1
  refine sum_congr rfl fun r _ => ?_
  simp only [A, E, D]
  split_ifs <;> ring

/-! ### (U2) with `S = min(R,H)`, `ρ = min(S,F)`. -/
theorem u2_check (A : ℕ → ℝ) {ℓ N R H F : ℕ} (hℓN : min N R ≤ ℓ) (hℓR : ℓ ≤ R) :
    A (min (min R H) F) = (if min R H < N then A (min R H) else A ℓ) +
      (if min (min R H) F < N then A (min (min R H) F) -
        (if min R H < N then A (min R H) else A ℓ) else 0) +
      ∑ r ∈ Ico N R, (if N ≤ min (min R H) F then
        (if min (min R H) F ≤ r then A r - A (r + 1) else 0) -
          (if ℓ ≤ r then A r - A (r + 1) else 0) else 0) :=
  telescope_split A (min_le_left _ _) ((min_le_left _ _).trans (min_le_left _ _)) hℓN hℓR

/-! ### RD14 (`dv_min`) at the source's hypothesis. -/
theorem rd14_check {Ω : Type} [Fintype Ω] (μ F : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    (hμ1 : ∑ ω, μ ω = 1) {ε A : ℝ} (hε : ε < 1)
    (h : ∑ ω, tilt μ F ω * F ω ≤ ε * (A + kl (tilt μ F) μ)) :
    Real.log (∑ ω, μ ω * Real.exp (F ω)) ≤ ε * A := dv_min μ F hμ hμ1 hε h

end CritFPTAS.SCProb.Check
