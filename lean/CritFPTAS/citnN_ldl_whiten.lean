import CritFPTAS.citnDefsNodes

/-!
# citn node `ldl_whiten` (Node CN-C3: approximate Gram and LDLᵀ whitening, contact.md Lemma 8)

Frozen statement: `lean/CritFPTAS/CITNNodes.lean:99`, theorem `CritFPTAS.CITN.ldl_whiten` (v1); its
type is `P_ldl_whiten` (`citnDefsNodes.lean:272`).  Proved here as `N.ldl_whiten : P_ldl_whiten`;
`N.ldl_whiten_proof` restates the frozen statement verbatim (same binders).  No other node is
assumed (the allowed `nys_contr` is not needed).

Source (contact.md Lemma 8): "`G̃` is symmetric with `‖G̃ − G‖ ≤ ζ_G ≤ δ²/2`, and
`Π̃ = Y(G̃+Λ)^{-1}Y^*`. `LDLᵀ = G̃ + Λ` is the exact rational LDLᵀ. … `D̂` is diagonal and rational
with `|d̂_i² d_i − 1| ≤ ρ ≤ 1/2`. `U = YL^{-T}D̂`. *Conclusion.* 1. `‖Π̃ − Π‖ ≤ 2ζ_G/δ²`;
2. `‖U‖² ≤ 1 + ρ + 4ζ_G/δ²`; 3. `‖UU^* − Π̃‖ ≤ ρ(1 + 2ζ_G/δ²)`."

## Proof (elementary quadratic forms; no spectral theorem, no square roots of matrices)

Over `ℝ` put `Λ_i = δ²/c_i ≥ δ²`, `G = gramM μ y`, `Ã = G̃ + Λ = L D Lᵀ`, `A = G + Λ`,
`E = G̃ − G`, `W = D̂ L⁻¹` (`L⁻¹ = Li`; `Li L = 1` from `L Li = 1`).
* `E` is symmetric with `|xᵀEx| ≤ ζ|x|²`, hence `|vᵀEw| ≤ ζ|v||w|` (polarization + the
  discriminant, `ldl_whiten_bilin`).
* `xᵀGx + (δ² − ζ)|x|² ≤ xᵀÃx` and `xᵀÃx = Σ_k D_k (Lᵀx)_k²`; with `x = Li^T e_k` this gives
  `D_k > 0`.  `xᵀGx + δ²|x|² ≤ xᵀAx`, so `A` is invertible.
* (2) `‖Ux‖² = wᵀGw ≤ wᵀÃw = Σ_k D_k d̂_k² x_k² ≤ (1+ρ)|x|²` with `w = Liᵀ D̂ x` (stronger than
  the source: `G ⪯ Ã` because `Λ ⪰ δ² ⪰ ζ`).
* (1)+(3) For `a = Y*g`, `b = Y*f` put `α = Li a`, `β = Li b`, `Q(a,b) = Σ_k α_k β_k / D_k`
  (`= aᵀÃ⁻¹b`), `v = Liᵀ D⁻¹ Li a` (`Ã v = a`) and `w = A⁻¹ b`.  Then
  `⟨g, UU*f⟩ − Q(a,b) = Σ_k (d̂_k² D_k − 1) α_k β_k / D_k`, bounded by `ρ √Q(a,a) √Q(b,b)` (weighted
  Cauchy–Schwarz), and `Q(a,a) ≤ ‖g‖²` (`‖Yv‖² ≤ vᵀÃv = Q(a,a) = ⟨Yv, g⟩`), so `‖Π̃‖ ≤ 1`;
  `⟨g, Πf⟩ − Q(a,b) = vᵀ E w`, with `(δ²/2)|v|² ≤ ‖g‖²` and `δ²|w|² ≤ ‖f‖²`, bounded by
  `(2ζ/δ²)‖g‖‖f‖`.  Hence `|⟨g, (UU* − Π)f⟩| ≤ (ρ + 2ζ/δ²)‖g‖‖f‖`; taking `g = (UU* − Π)f`
  gives `‖(UU* − Π)f‖² ≤ (ρ + 2ζ/δ²)²‖f‖²`, and `ρ + 2ζ/δ² ≤ 2ζ/δ² + ρ(1 + 2ζ/δ²)`.

Null weights `μ_p = 0` are harmless: only `μ ≥ 0` is used (seminorm Cauchy–Schwarz).  The
hypothesis `ρ ≤ 1/2` is not needed.

## Reuse

Mathlib `discrim_le_zero`, `Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul` (weighted Cauchy–Schwarz),
`Matrix.exists_mulVec_eq_zero_iff`, `Matrix.mul_nonsing_inv`, `mul_eq_one_comm` (matrices are
Dedekind-finite), `RingHom.mapMatrix`, `Matrix.transpose_map`, `Matrix.diagonal_map`,
`Matrix.mulVec_mulVec`, `Matrix.dotProduct_mulVec`, `Matrix.mulVec_transpose`,
`Matrix.vecMul_transpose`, `Matrix.mulVec_diagonal`, `dotProduct_self_eq_zero`,
`Real.abs_le_sqrt`, `Real.sqrt_mul`, `Real.sqrt_sq`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.CITN.N

open Finset Matrix
open CritFPTAS CritFPTAS.CITN

section LdlWhiten

/-! ### 1. Weighted `L²(μ)` on a finite set -/

section Weighted

variable {ι : Type*} [Fintype ι]

theorem ldl_whiten_wsq_nonneg (μ : ι → ℝ) (hμ : ∀ p, 0 ≤ μ p) (f : ι → ℝ) : 0 ≤ wsq μ f :=
  Finset.sum_nonneg fun p _ => mul_nonneg (hμ p) (sq_nonneg _)

theorem ldl_whiten_wsq_eq_wip (μ : ι → ℝ) (f : ι → ℝ) : wsq μ f = wip μ f f := by
  unfold wsq wip
  exact Finset.sum_congr rfl fun p _ => by ring

theorem ldl_whiten_wip_comm (μ : ι → ℝ) (f g : ι → ℝ) : wip μ f g = wip μ g f := by
  unfold wip
  exact Finset.sum_congr rfl fun p _ => by ring

/-- Cauchy–Schwarz for the weighted (semi-)inner product. -/
theorem ldl_whiten_wip_sq_le (μ : ι → ℝ) (hμ : ∀ p, 0 ≤ μ p) (f g : ι → ℝ) :
    wip μ f g ^ 2 ≤ wsq μ f * wsq μ g := by
  unfold wip wsq
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun p _ => mul_nonneg (hμ p) (sq_nonneg _)) (fun p _ => mul_nonneg (hμ p) (sq_nonneg _))
    (fun p _ => le_of_eq (by ring))

theorem ldl_whiten_wip_sub (μ : ι → ℝ) (g F H : ι → ℝ) :
    wip μ g (fun p => F p - H p) = wip μ g F - wip μ g H := by
  unfold wip
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun p _ => by ring

theorem ldl_whiten_wip_comb (μ : ι → ℝ) {m : ℕ} (y : Fin m → ι → ℝ) (x : Fin m → ℝ)
    (g : ι → ℝ) : wip μ (fun p => ∑ i, x i * y i p) g = ∑ i, x i * wip μ (y i) g := by
  unfold wip
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => by ring

theorem ldl_whiten_wip_quad (μ : ι → ℝ) {m : ℕ} (y : Fin m → ι → ℝ) (x z : Fin m → ℝ) :
    wip μ (fun p => ∑ i, x i * y i p) (fun p => ∑ k, z k * y k p) =
      x ⬝ᵥ (gramM μ y *ᵥ z) := by
  rw [ldl_whiten_wip_comb]
  simp only [dotProduct, mulVec, gramM]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ldl_whiten_wip_comm μ (y i), ldl_whiten_wip_comb]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by rw [ldl_whiten_wip_comm μ (y k) (y i)]; ring

theorem ldl_whiten_wsq_comb (μ : ι → ℝ) {m : ℕ} (y : Fin m → ι → ℝ) (x : Fin m → ℝ) :
    wsq μ (fun p => ∑ i, x i * y i p) = x ⬝ᵥ (gramM μ y *ᵥ x) := by
  rw [ldl_whiten_wsq_eq_wip, ldl_whiten_wip_quad]

theorem ldl_whiten_gram_nonneg (μ : ι → ℝ) (hμ : ∀ p, 0 ≤ μ p) {m : ℕ} (y : Fin m → ι → ℝ)
    (x : Fin m → ℝ) : 0 ≤ x ⬝ᵥ (gramM μ y *ᵥ x) := by
  rw [← ldl_whiten_wsq_comb]
  exact ldl_whiten_wsq_nonneg μ hμ _

theorem ldl_whiten_gram_transpose (μ : ι → ℝ) {m : ℕ} (y : Fin m → ι → ℝ) :
    (gramM μ y)ᵀ = gramM μ y := by
  ext i k
  simp only [transpose_apply, gramM]
  exact ldl_whiten_wip_comm μ _ _

end Weighted

/-! ### 2. Real arithmetic -/

theorem ldl_whiten_abs_le_of_sq {X C P Q : ℝ} (hC : 0 ≤ C) (hP : 0 ≤ P)
    (h : X ^ 2 ≤ C ^ 2 * P * Q) : |X| ≤ C * Real.sqrt P * Real.sqrt Q := by
  have h1 := Real.abs_le_sqrt h
  rwa [Real.sqrt_mul (mul_nonneg (sq_nonneg C) hP), Real.sqrt_mul (sq_nonneg C),
    Real.sqrt_sq hC] at h1

theorem ldl_whiten_le_sq_of_le {S F c : ℝ} (hS : 0 ≤ S) (hF : 0 ≤ F) (hc : 0 ≤ c)
    (h : S ≤ c * Real.sqrt S * Real.sqrt F) : S ≤ c ^ 2 * F := by
  have hs := Real.sq_sqrt hS
  have hf := Real.sq_sqrt hF
  have hs0 : 0 ≤ Real.sqrt S := Real.sqrt_nonneg S
  have hf0 : 0 ≤ Real.sqrt F := Real.sqrt_nonneg F
  have h1 : Real.sqrt S ≤ c * Real.sqrt F := by
    rcases hs0.eq_or_lt with h0 | h0
    · rw [← h0]
      exact mul_nonneg hc hf0
    · have h2 : Real.sqrt S * Real.sqrt S ≤ Real.sqrt S * (c * Real.sqrt F) := by
        nlinarith
      exact le_of_mul_le_mul_left h2 h0
  calc S = Real.sqrt S ^ 2 := hs.symm
    _ ≤ (c * Real.sqrt F) ^ 2 := pow_le_pow_left₀ hs0 h1 2
    _ = c ^ 2 * F := by rw [mul_pow, hf]

/-- From `X² ≤ X·Y` and `0 ≤ Y`: `X ≤ Y`. -/
theorem ldl_whiten_le_of_sq_le_mul {X Y : ℝ} (hY : 0 ≤ Y) (h : X ^ 2 ≤ X * Y) :
    X ≤ Y := by
  nlinarith

/-! ### 3. Linear algebra on `Fin m → ℝ` -/

section LinAlg

variable {m : ℕ}

theorem ldl_whiten_dot_self_nonneg (x : Fin m → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

theorem ldl_whiten_dot_self_pos (x : Fin m → ℝ) (hx : x ≠ 0) : 0 < x ⬝ᵥ x :=
  lt_of_le_of_ne (ldl_whiten_dot_self_nonneg x) (Ne.symm (mt dotProduct_self_eq_zero.mp hx))

/-- A symmetric matrix whose quadratic form is bounded by `ζ|x|²` has bilinear form bounded by
`ζ|v||w|` (polarization and the discriminant of `t ↦ ζ|v + tw|² + ζ|v − tw|² − 4t vᵀEw`). -/
theorem ldl_whiten_bilin (E : Matrix (Fin m) (Fin m) ℝ) (hE : Eᵀ = E) (ζ : ℝ)
    (h : ∀ x : Fin m → ℝ, |x ⬝ᵥ (E *ᵥ x)| ≤ ζ * (x ⬝ᵥ x)) (v w : Fin m → ℝ) :
    (v ⬝ᵥ (E *ᵥ w)) ^ 2 ≤ ζ ^ 2 * (v ⬝ᵥ v) * (w ⬝ᵥ w) := by
  have hsym : w ⬝ᵥ (E *ᵥ v) = v ⬝ᵥ (E *ᵥ w) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hE, dotProduct_comm]
  have key : ∀ t : ℝ, 0 ≤ (2 * ζ * (w ⬝ᵥ w)) * (t * t) + (-4 * (v ⬝ᵥ (E *ᵥ w))) * t +
      2 * ζ * (v ⬝ᵥ v) := by
    intro t
    have h1 := (abs_le.mp (h (v + t • w))).2
    have h2 := (abs_le.mp (h (v - t • w))).1
    simp only [mulVec_add, mulVec_sub, mulVec_smul, dotProduct_add, add_dotProduct,
      dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, hsym,
      dotProduct_comm w v] at h1 h2
    nlinarith [h1, h2]
  have hd := discrim_le_zero key
  unfold discrim at hd
  nlinarith [hd]

theorem ldl_whiten_quad_ldl (L : Matrix (Fin m) (Fin m) ℝ) (D : Fin m → ℝ) (x : Fin m → ℝ) :
    x ⬝ᵥ ((L * diagonal D * Lᵀ) *ᵥ x) = ∑ k, D k * (Lᵀ *ᵥ x) k ^ 2 := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem ldl_whiten_mulVec_ldl (L : Matrix (Fin m) (Fin m) ℝ) (D : Fin m → ℝ) (x : Fin m → ℝ) :
    (L * diagonal D * Lᵀ) *ᵥ x = L *ᵥ (fun k => D k * (Lᵀ *ᵥ x) k) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  congr 1
  ext k
  exact mulVec_diagonal _ _ k

theorem ldl_whiten_transfer (L Li : Matrix (Fin m) (Fin m) ℝ) (h : Li * L = 1)
    (z : Fin m → ℝ) : Lᵀ *ᵥ (Liᵀ *ᵥ z) = z := by
  rw [mulVec_mulVec, ← transpose_mul, h, transpose_one, one_mulVec]

theorem ldl_whiten_dot_symm (A : Matrix (Fin m) (Fin m) ℝ) (hA : Aᵀ = A) (v w : Fin m → ℝ) :
    (A *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (A *ᵥ w) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hA, dotProduct_comm]

/-- Weighted Cauchy–Schwarz with a bounded multiplier `e`. -/
theorem ldl_whiten_cs_weighted (D e α β : Fin m → ℝ) (ρ : ℝ) (hD : ∀ k, 0 < D k)
    (he : ∀ k, |e k| ≤ ρ) :
    (∑ k, e k * α k * β k / D k) ^ 2 ≤
      ρ ^ 2 * (∑ k, α k * α k / D k) * (∑ k, β k * β k / D k) := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun k => e k * α k * β k / D k)
    (f := fun k => ρ ^ 2 * (α k * α k / D k))
    (g := fun k => β k * β k / D k)
    (fun k _ => mul_nonneg (sq_nonneg ρ) (div_nonneg (mul_self_nonneg _) (hD k).le))
    (fun k _ => div_nonneg (mul_self_nonneg _) (hD k).le)
    (fun k _ => by
      have hDk := hD k
      have hek : e k ^ 2 ≤ ρ ^ 2 := sq_le_sq' (abs_le.mp (he k)).1 (abs_le.mp (he k)).2
      have hX : 0 ≤ α k * α k / D k * (β k * β k / D k) :=
        mul_nonneg (div_nonneg (mul_self_nonneg _) hDk.le) (div_nonneg (mul_self_nonneg _) hDk.le)
      calc (e k * α k * β k / D k) ^ 2 = e k ^ 2 * (α k * α k / D k * (β k * β k / D k)) := by
            field_simp
        _ ≤ ρ ^ 2 * (α k * α k / D k * (β k * β k / D k)) := mul_le_mul_of_nonneg_right hek hX
        _ = ρ ^ 2 * (α k * α k / D k) * (β k * β k / D k) := by ring)
  rw [← Finset.mul_sum] at h
  simpa only [mul_assoc] using h

end LinAlg

/-! ### 4. The core statement over `ℝ` -/

/-- **Core of CN-C3 over `ℝ`.**  `Ã = G̃ + Λ = L D Lᵀ`, `L Li = 1`, `|d_k² D_k − 1| ≤ ρ`,
`u_k = Σ_i d_k Li_{ki} y_i`; conclusions `‖Ux‖² ≤ (1+ρ)|x|²` and
`‖(UU* − Π)f‖² ≤ (ρ + 2ζ/δ²)²‖f‖²`. -/
theorem ldl_whiten_core {ι : Type*} [Fintype ι] (μ : ι → ℝ) (hμ : ∀ p, 0 ≤ μ p) {m : ℕ}
    (y : Fin m → ι → ℝ) (Λ : Fin m → ℝ) (δ2 ζ ρ : ℝ) (hδ2 : 0 < δ2) (hζ0 : 0 ≤ ζ)
    (hζ : ζ ≤ δ2 / 2) (hΛ : ∀ i, δ2 ≤ Λ i) (Gr : Matrix (Fin m) (Fin m) ℝ) (hGr : Grᵀ = Gr)
    (hE : ∀ x : Fin m → ℝ, |x ⬝ᵥ ((Gr - gramM μ y) *ᵥ x)| ≤ ζ * (x ⬝ᵥ x))
    (Lr Lir : Matrix (Fin m) (Fin m) ℝ) (Dr : Fin m → ℝ)
    (hAt : Gr + diagonal Λ = Lr * diagonal Dr * Lrᵀ) (hLLi : Lr * Lir = 1)
    (dr : Fin m → ℝ) (hρ0 : 0 ≤ ρ) (hdr : ∀ k, |dr k ^ 2 * Dr k - 1| ≤ ρ)
    (u : Fin m → ι → ℝ) (hu : ∀ k p, u k p = ∑ i, dr k * Lir k i * y i p) :
    (∀ x : Fin m → ℝ, wsq μ (fun p => ∑ k, x k * u k p) ≤ (1 + ρ) * ∑ k, x k ^ 2) ∧
    ∀ f : ι → ℝ, wsq μ (fun p => colProj μ u f p - nysProj μ y Λ f p) ≤
      (ρ + 2 * ζ / δ2) ^ 2 * wsq μ f := by
  have hLiL : Lir * Lr = 1 := mul_eq_one_comm.mp hLLi
  have hδ2ne : δ2 ≠ 0 := hδ2.ne'
  obtain ⟨G, hGd⟩ : ∃ M : Matrix (Fin m) (Fin m) ℝ, M = gramM μ y := ⟨_, rfl⟩
  obtain ⟨At, hAtd⟩ : ∃ M : Matrix (Fin m) (Fin m) ℝ, M = Gr + diagonal Λ := ⟨_, rfl⟩
  obtain ⟨A, hAd⟩ : ∃ M : Matrix (Fin m) (Fin m) ℝ, M = G + diagonal Λ := ⟨_, rfl⟩
  obtain ⟨E, hEd⟩ : ∃ M : Matrix (Fin m) (Fin m) ℝ, M = Gr - G := ⟨_, rfl⟩
  rw [← hGd, ← hEd] at hE
  have h_At : At = Lr * diagonal Dr * Lrᵀ := hAtd.trans hAt
  have h_G_symm : Gᵀ = G := by rw [hGd]; exact ldl_whiten_gram_transpose μ y
  have h_At_symm : Atᵀ = At := by rw [hAtd, transpose_add, hGr, diagonal_transpose]
  have h_E_symm : Eᵀ = E := by rw [hEd, transpose_sub, hGr, h_G_symm]
  have h_G0 : ∀ x : Fin m → ℝ, 0 ≤ x ⬝ᵥ (G *ᵥ x) := fun x => by
    rw [hGd]; exact ldl_whiten_gram_nonneg μ hμ y x
  have h_diag : ∀ x : Fin m → ℝ, δ2 * (x ⬝ᵥ x) ≤ x ⬝ᵥ (diagonal Λ *ᵥ x) := by
    intro x
    simp only [dotProduct, mulVec_diagonal, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    nlinarith [mul_nonneg (sub_nonneg.mpr (hΛ i)) (mul_self_nonneg (x i))]
  have h_At_lb : ∀ x : Fin m → ℝ,
      x ⬝ᵥ (G *ᵥ x) + (δ2 - ζ) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (At *ᵥ x) := by
    intro x
    have e1 : x ⬝ᵥ (At *ᵥ x) =
        x ⬝ᵥ (G *ᵥ x) + x ⬝ᵥ (E *ᵥ x) + x ⬝ᵥ (diagonal Λ *ᵥ x) := by
      have hAtE : At = G + E + diagonal Λ := by rw [hAtd, hEd]; abel
      rw [hAtE, add_mulVec, add_mulVec, dotProduct_add, dotProduct_add]
    have h1 := (abs_le.mp (hE x)).1
    have h2 := h_diag x
    rw [e1]
    linarith
  have h_A_lb : ∀ x : Fin m → ℝ, x ⬝ᵥ (G *ᵥ x) + δ2 * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) := by
    intro x
    rw [hAd, add_mulVec, dotProduct_add]
    linarith [h_diag x]
  have h_GAt : ∀ x : Fin m → ℝ, x ⬝ᵥ (G *ᵥ x) ≤ x ⬝ᵥ (At *ᵥ x) := by
    intro x
    have h1 := h_At_lb x
    have h2 : 0 ≤ (δ2 - ζ) * (x ⬝ᵥ x) :=
      mul_nonneg (by linarith) (ldl_whiten_dot_self_nonneg x)
    linarith
  have h_D_pos : ∀ k, 0 < Dr k := by
    intro k
    have hx : Lrᵀ *ᵥ (Lirᵀ *ᵥ Pi.single k (1 : ℝ)) = Pi.single k 1 :=
      ldl_whiten_transfer Lr Lir hLiL _
    have hq : (Lirᵀ *ᵥ Pi.single k (1 : ℝ)) ⬝ᵥ (At *ᵥ (Lirᵀ *ᵥ Pi.single k (1 : ℝ))) = Dr k := by
      rw [h_At, ldl_whiten_quad_ldl, hx]
      simp [Pi.single_apply]
    have hne : Lirᵀ *ᵥ Pi.single k (1 : ℝ) ≠ 0 := by
      intro h0
      rw [h0, mulVec_zero] at hx
      have := congrFun hx k
      simp at this
    have hpos := ldl_whiten_dot_self_pos _ hne
    have h1 := h_At_lb (Lirᵀ *ᵥ Pi.single k (1 : ℝ))
    have h2 := h_G0 (Lirᵀ *ᵥ Pi.single k (1 : ℝ))
    rw [hq] at h1
    have h3 : 0 < δ2 - ζ := by linarith
    nlinarith [mul_pos h3 hpos]
  have h_A_inv : A * A⁻¹ = 1 := by
    apply Matrix.mul_nonsing_inv
    rw [isUnit_iff_ne_zero]
    intro hdet
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have h1 := h_A_lb v
    rw [hv, dotProduct_zero] at h1
    have h2 := h_G0 v
    have h3 := ldl_whiten_dot_self_pos v hv0
    nlinarith [mul_pos hδ2 h3]
  -- the whitened inverse `Ã⁻¹ a = Liᵀ D⁻¹ Li a` and its quadratic form `Q`
  obtain ⟨vv, hvv⟩ : ∃ vv : (Fin m → ℝ) → Fin m → ℝ,
      vv = fun a => Lirᵀ *ᵥ fun k => (Lir *ᵥ a) k / Dr k := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : (Fin m → ℝ) → (Fin m → ℝ) → ℝ,
      Q = fun a b => ∑ k, (Lir *ᵥ a) k * (Lir *ᵥ b) k / Dr k := ⟨_, rfl⟩
  obtain ⟨ys, hys⟩ : ∃ ys : (ι → ℝ) → Fin m → ℝ, ys = fun h i => wip μ (y i) h := ⟨_, rfl⟩
  have hysi : ∀ h i, ys h i = wip μ (y i) h := fun h i => by rw [hys]
  have hQab : ∀ a b, Q a b = ∑ k, (Lir *ᵥ a) k * (Lir *ᵥ b) k / Dr k := fun a b => by rw [hQ]
  have V1 : ∀ a, At *ᵥ vv a = a := by
    intro a
    rw [hvv, h_At, ldl_whiten_mulVec_ldl, ldl_whiten_transfer Lr Lir hLiL]
    have : (fun k => Dr k * ((Lir *ᵥ a) k / Dr k)) = Lir *ᵥ a :=
      funext fun k => mul_div_cancel₀ _ (h_D_pos k).ne'
    rw [this, mulVec_mulVec, hLLi, one_mulVec]
  have V2 : ∀ a b, vv a ⬝ᵥ b = Q a b := by
    intro a b
    rw [hvv, hQab, dotProduct_comm, dotProduct_mulVec, vecMul_transpose]
    simp only [dotProduct]
    exact Finset.sum_congr rfl fun k _ => by ring
  have V3 : ∀ a, vv a ⬝ᵥ (At *ᵥ vv a) = Q a a := fun a => by rw [V1, V2]
  have hQ0 : ∀ a, 0 ≤ Q a a := fun a => by
    rw [hQab]
    exact Finset.sum_nonneg fun k _ => div_nonneg (mul_self_nonneg _) (h_D_pos k).le
  have V4 : ∀ h : ι → ℝ, Q (ys h) (ys h) ≤ wsq μ h := by
    intro h
    have e2 : vv (ys h) ⬝ᵥ ys h = wip μ (fun p => ∑ i, vv (ys h) i * y i p) h := by
      rw [ldl_whiten_wip_comb]
      simp only [dotProduct, hysi]
    have e3 := ldl_whiten_wip_sq_le μ hμ (fun p => ∑ i, vv (ys h) i * y i p) h
    rw [ldl_whiten_wsq_comb, ← hGd, ← e2, V2] at e3
    have e4 := h_GAt (vv (ys h))
    rw [V3] at e4
    have e6 := ldl_whiten_wsq_nonneg μ hμ h
    exact ldl_whiten_le_of_sq_le_mul e6
      (le_trans e3 (mul_le_mul_of_nonneg_right e4 e6))
  have V5 : ∀ a, (δ2 - ζ) * (vv a ⬝ᵥ vv a) ≤ Q a a := by
    intro a
    have h1 := h_At_lb (vv a)
    have h2 := h_G0 (vv a)
    rw [V3] at h1
    linarith
  refine ⟨?_, ?_⟩
  · -- (2): `‖Ux‖² ≤ (1+ρ)|x|²`
    intro x
    have hfun : (fun p => ∑ k, x k * u k p) =
        fun p => ∑ i, (Lirᵀ *ᵥ fun k => dr k * x k) i * y i p := by
      funext p
      simp only [hu, mulVec, dotProduct, transpose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    rw [hfun, ldl_whiten_wsq_comb, ← hGd]
    have h1 := h_GAt (Lirᵀ *ᵥ fun k => dr k * x k)
    have h2 : (Lirᵀ *ᵥ fun k => dr k * x k) ⬝ᵥ (At *ᵥ (Lirᵀ *ᵥ fun k => dr k * x k)) =
        ∑ k, Dr k * (dr k * x k) ^ 2 := by
      rw [h_At, ldl_whiten_quad_ldl, ldl_whiten_transfer Lr Lir hLiL]
    have h3 : ∑ k, Dr k * (dr k * x k) ^ 2 ≤ (1 + ρ) * ∑ k, x k ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have h4 := (abs_le.mp (hdr k)).2
      calc Dr k * (dr k * x k) ^ 2 = (dr k ^ 2 * Dr k) * x k ^ 2 := by ring
        _ ≤ (1 + ρ) * x k ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    linarith
  · -- (1)+(3): `‖(UU* − Π)f‖² ≤ (ρ + 2ζ/δ²)²‖f‖²`
    intro f
    obtain ⟨w, hw⟩ : ∃ w : Fin m → ℝ, w = A⁻¹ *ᵥ ys f := ⟨_, rfl⟩
    have W1 : A *ᵥ w = ys f := by rw [hw, mulVec_mulVec, h_A_inv, one_mulVec]
    have W2 : w ⬝ᵥ (A *ᵥ w) ≤ wsq μ f := by
      rw [W1]
      have e2 : w ⬝ᵥ ys f = wip μ (fun p => ∑ i, w i * y i p) f := by
        rw [ldl_whiten_wip_comb]
        simp only [dotProduct, hysi]
      have e3 := ldl_whiten_wip_sq_le μ hμ (fun p => ∑ i, w i * y i p) f
      rw [ldl_whiten_wsq_comb, ← hGd, ← e2] at e3
      have e4 := h_A_lb w
      rw [W1] at e4
      have e5 := h_G0 w
      have e6 := ldl_whiten_dot_self_nonneg w
      have e7 := ldl_whiten_wsq_nonneg μ hμ f
      have e8 : w ⬝ᵥ (G *ᵥ w) ≤ w ⬝ᵥ ys f := by nlinarith
      exact ldl_whiten_le_of_sq_le_mul e7
        (le_trans e3 (mul_le_mul_of_nonneg_right e8 e7))
    have W3 : δ2 * (w ⬝ᵥ w) ≤ wsq μ f := by
      have h1 := h_A_lb w
      have h2 := h_G0 w
      linarith
    have U1 : ∀ (h : ι → ℝ) k, wip μ (u k) h = dr k * (Lir *ᵥ ys h) k := by
      intro h k
      have : u k = fun p => ∑ i, dr k * Lir k i * y i p := funext (hu k)
      rw [this, ldl_whiten_wip_comb]
      simp only [mulVec, dotProduct, hysi, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have U2 : ∀ g : ι → ℝ, wip μ g (colProj μ u f) =
        ∑ k, (dr k * (Lir *ᵥ ys f) k) * (dr k * (Lir *ᵥ ys g) k) := by
      intro g
      have : colProj μ u f = fun p => ∑ k, wip μ (u k) f * u k p := by
        funext p
        simp only [colProj]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [this, ldl_whiten_wip_comm μ g, ldl_whiten_wip_comb]
      exact Finset.sum_congr rfl fun k _ => by rw [U1, U1]
    have U3 : ∀ g : ι → ℝ, wip μ g (nysProj μ y Λ f) = ys g ⬝ᵥ w := by
      intro g
      have : nysProj μ y Λ f = fun p => ∑ i, w i * y i p := by
        funext p
        rw [hw]
        simp only [nysProj, mulVec, dotProduct, hysi, Finset.sum_mul, ← hGd, ← hAd]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
      rw [this, ldl_whiten_wip_comm μ g, ldl_whiten_wip_comb]
      simp only [dotProduct, hysi]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hAtA : At - A = E := by rw [hAtd, hAd, hEd]; abel
    obtain ⟨T, hT⟩ : ∃ T : ι → ℝ, T = fun p => colProj μ u f p - nysProj μ y Λ f p :=
      ⟨_, rfl⟩
    have hc0 : 0 ≤ ρ + 2 * ζ / δ2 := by positivity
    have B : ∀ g : ι → ℝ, |wip μ g T| ≤
        (ρ + 2 * ζ / δ2) * Real.sqrt (wsq μ g) * Real.sqrt (wsq μ f) := by
      intro g
      have hg0 := ldl_whiten_wsq_nonneg μ hμ g
      have hf0 := ldl_whiten_wsq_nonneg μ hμ f
      rw [hT, ldl_whiten_wip_sub, U2, U3]
      have e1 : ys g ⬝ᵥ w - Q (ys g) (ys f) = vv (ys g) ⬝ᵥ (E *ᵥ w) := by
        calc ys g ⬝ᵥ w - Q (ys g) (ys f)
            = (At *ᵥ vv (ys g)) ⬝ᵥ w - vv (ys g) ⬝ᵥ (A *ᵥ w) := by rw [V1, V2, W1]
          _ = vv (ys g) ⬝ᵥ (At *ᵥ w) - vv (ys g) ⬝ᵥ (A *ᵥ w) := by
            rw [ldl_whiten_dot_symm At h_At_symm]
          _ = vv (ys g) ⬝ᵥ (E *ᵥ w) := by rw [← dotProduct_sub, ← sub_mulVec, hAtA]
      have e2 : ∑ k, (dr k * (Lir *ᵥ ys f) k) * (dr k * (Lir *ᵥ ys g) k) - Q (ys g) (ys f) =
          ∑ k, (dr k ^ 2 * Dr k - 1) * (Lir *ᵥ ys g) k * (Lir *ᵥ ys f) k / Dr k := by
        rw [hQab, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        have := (h_D_pos k).ne'
        field_simp
      -- the whitening error (3)
      have hX1 : |∑ k, (dr k ^ 2 * Dr k - 1) * (Lir *ᵥ ys g) k * (Lir *ᵥ ys f) k / Dr k| ≤
          ρ * Real.sqrt (wsq μ g) * Real.sqrt (wsq μ f) := by
        apply ldl_whiten_abs_le_of_sq hρ0 hg0
        have h1 := ldl_whiten_cs_weighted Dr (fun k => dr k ^ 2 * Dr k - 1) (Lir *ᵥ ys g)
          (Lir *ᵥ ys f) ρ h_D_pos hdr
        rw [← hQab, ← hQab] at h1
        refine h1.trans ?_
        exact mul_le_mul (mul_le_mul_of_nonneg_left (V4 g) (sq_nonneg ρ)) (V4 f) (hQ0 _)
          (mul_nonneg (sq_nonneg ρ) hg0)
      -- the Gram perturbation (1)
      have hX2 : |vv (ys g) ⬝ᵥ (E *ᵥ w)| ≤
          2 * ζ / δ2 * Real.sqrt (wsq μ g) * Real.sqrt (wsq μ f) := by
        apply ldl_whiten_abs_le_of_sq (by positivity) hg0
        have h1 := ldl_whiten_bilin E h_E_symm ζ hE (vv (ys g)) w
        have h2 := V5 (ys g)
        have h3 := V4 g
        have hX : 0 ≤ vv (ys g) ⬝ᵥ vv (ys g) := ldl_whiten_dot_self_nonneg _
        have hY : 0 ≤ w ⬝ᵥ w := ldl_whiten_dot_self_nonneg _
        have hP : δ2 / 2 * (vv (ys g) ⬝ᵥ vv (ys g)) ≤ wsq μ g := by
          have : δ2 / 2 * (vv (ys g) ⬝ᵥ vv (ys g)) ≤ (δ2 - ζ) * (vv (ys g) ⬝ᵥ vv (ys g)) :=
            mul_le_mul_of_nonneg_right (by linarith) hX
          linarith
        have hPQ : (δ2 / 2 * (vv (ys g) ⬝ᵥ vv (ys g))) * (δ2 * (w ⬝ᵥ w)) ≤
            wsq μ g * wsq μ f :=
          mul_le_mul hP W3 (mul_nonneg hδ2.le hY) hg0
        calc (vv (ys g) ⬝ᵥ (E *ᵥ w)) ^ 2
            ≤ ζ ^ 2 * (vv (ys g) ⬝ᵥ vv (ys g)) * (w ⬝ᵥ w) := h1
          _ ≤ 2 * ζ ^ 2 * (vv (ys g) ⬝ᵥ vv (ys g)) * (w ⬝ᵥ w) := by
            nlinarith [mul_nonneg (mul_nonneg (sq_nonneg ζ) hX) hY]
          _ = (2 * ζ / δ2) ^ 2 *
              ((δ2 / 2 * (vv (ys g) ⬝ᵥ vv (ys g))) * (δ2 * (w ⬝ᵥ w))) := by
            field_simp
          _ ≤ (2 * ζ / δ2) ^ 2 * (wsq μ g * wsq μ f) :=
            mul_le_mul_of_nonneg_left hPQ (sq_nonneg _)
          _ = (2 * ζ / δ2) ^ 2 * wsq μ g * wsq μ f := by ring
      have hsplit : ∑ k, (dr k * (Lir *ᵥ ys f) k) * (dr k * (Lir *ᵥ ys g) k) - ys g ⬝ᵥ w =
          (∑ k, (dr k ^ 2 * Dr k - 1) * (Lir *ᵥ ys g) k * (Lir *ᵥ ys f) k / Dr k) -
            vv (ys g) ⬝ᵥ (E *ᵥ w) := by
        linarith
      rw [hsplit]
      have a1 := abs_le.mp hX1
      have a2 := abs_le.mp hX2
      refine abs_le.mpr ⟨?_, ?_⟩ <;> nlinarith
    have hT0 := ldl_whiten_wsq_nonneg μ hμ T
    have h1 : wsq μ T ≤ (ρ + 2 * ζ / δ2) * Real.sqrt (wsq μ T) * Real.sqrt (wsq μ f) :=
      calc wsq μ T = wip μ T T := ldl_whiten_wsq_eq_wip μ T
        _ ≤ |wip μ T T| := le_abs_self _
        _ ≤ _ := B T
    have h2 := ldl_whiten_le_sq_of_le hT0 (ldl_whiten_wsq_nonneg μ hμ f) hc0 h1
    rw [hT] at h2
    exact h2

/-! ### 5. The frozen statement -/

/-- **Node CN-C3 (contact.md Lemma 8), verbatim frozen statement** (`CITNNodes.lean:99`). -/
theorem ldl_whiten_proof {ι : Type*} [Fintype ι] (μ : ι → ℝ) (hμ : ∀ p, 0 ≤ μ p) {m : ℕ}
    (y : Fin m → ι → ℝ) (c : Fin m → ℚ) (hc : ∀ i, 0 < c i ∧ c i ≤ 1) (δ : ℚ) (hδ : 0 < δ)
    (Gt : Matrix (Fin m) (Fin m) ℚ) (hGs : ∀ i k, Gt i k = Gt k i) (ζG : ℝ) (hζ0 : 0 ≤ ζG)
    (hζ : ζG ≤ (δ : ℝ) ^ 2 / 2)
    (hG : ∀ x : Fin m → ℝ,
      |∑ i, ∑ k, x i * x k * ((Gt i k : ℝ) - gramM μ y i k)| ≤ ζG * ∑ i, x i ^ 2)
    (L : Matrix (Fin m) (Fin m) ℚ) (D : Fin m → ℚ)
    (hLDL : Gt + Matrix.diagonal (fun i => δ ^ 2 / c i) = L * Matrix.diagonal D * Lᵀ)
    (Li : Matrix (Fin m) (Fin m) ℚ) (hLi : L * Li = 1)
    (dh : Fin m → ℚ) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 2)
    (hdh : ∀ i, |(dh i : ℝ) ^ 2 * (D i : ℝ) - 1| ≤ ρ) :
    (∀ x : Fin m → ℝ, wsq μ (fun p => ∑ k, x k * ∑ i, ((dh k * Li k i : ℚ) : ℝ) * y i p) ≤
        (1 + ρ + 4 * ζG / (δ : ℝ) ^ 2) * ∑ k, x k ^ 2) ∧
    ∀ f : ι → ℝ,
      wsq μ (fun p => colProj μ (fun k p' => ∑ i, ((dh k * Li k i : ℚ) : ℝ) * y i p') f p -
          nysProj μ y (fun i => (δ : ℝ) ^ 2 / (c i : ℝ)) f p) ≤
        (2 * ζG / (δ : ℝ) ^ 2 + ρ * (1 + 2 * ζG / (δ : ℝ) ^ 2)) ^ 2 * wsq μ f := by
  have _hρ := hρ
  have hδr : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
  have hδ2 : (0 : ℝ) < (δ : ℝ) ^ 2 := by positivity
  have hΛ : ∀ i, (δ : ℝ) ^ 2 ≤ (fun i => (δ : ℝ) ^ 2 / (c i : ℝ)) i := by
    intro i
    have hc0 : (0 : ℝ) < c i := by exact_mod_cast (hc i).1
    have hc1 : (c i : ℝ) ≤ 1 := by exact_mod_cast (hc i).2
    show (δ : ℝ) ^ 2 ≤ (δ : ℝ) ^ 2 / (c i : ℝ)
    rw [le_div_iff₀ hc0]
    exact mul_le_of_le_one_right hδ2.le hc1
  have hGr : (Gt.map (fun q : ℚ => (q : ℝ)))ᵀ = Gt.map (fun q : ℚ => (q : ℝ)) := by
    ext i k
    simp only [transpose_apply, Matrix.map_apply]
    rw [hGs k i]
  have hE : ∀ x : Fin m → ℝ,
      |x ⬝ᵥ ((Gt.map (fun q : ℚ => (q : ℝ)) - gramM μ y) *ᵥ x)| ≤ ζG * (x ⬝ᵥ x) := by
    intro x
    have e1 : x ⬝ᵥ ((Gt.map (fun q : ℚ => (q : ℝ)) - gramM μ y) *ᵥ x) =
        ∑ i, ∑ k, x i * x k * ((Gt i k : ℝ) - gramM μ y i k) := by
      simp only [dotProduct, mulVec, Matrix.sub_apply, Matrix.map_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    have e2 : x ⬝ᵥ x = ∑ i, x i ^ 2 := by simp only [dotProduct, sq]
    rw [e1, e2]
    exact hG x
  have hAt : Gt.map (fun q : ℚ => (q : ℝ)) + diagonal (fun i => (δ : ℝ) ^ 2 / (c i : ℝ)) =
      L.map (fun q : ℚ => (q : ℝ)) * diagonal (fun i => (D i : ℝ)) *
        (L.map (fun q : ℚ => (q : ℝ)))ᵀ := by
    have h1 := congrArg (Rat.castHom ℝ).mapMatrix hLDL
    rw [map_add, map_mul, map_mul] at h1
    simp only [RingHom.mapMatrix_apply, Matrix.transpose_map, Rat.coe_castHom,
      Matrix.diagonal_map Rat.cast_zero, Rat.cast_div, Rat.cast_pow] at h1
    exact h1
  have hLLi : L.map (fun q : ℚ => (q : ℝ)) * Li.map (fun q : ℚ => (q : ℝ)) = 1 := by
    have h1 := congrArg (Rat.castHom ℝ).mapMatrix hLi
    rw [map_mul, map_one] at h1
    simpa only [RingHom.mapMatrix_apply, Rat.coe_castHom] using h1
  obtain ⟨h1, h2⟩ := ldl_whiten_core μ hμ y (fun i => (δ : ℝ) ^ 2 / (c i : ℝ)) ((δ : ℝ) ^ 2) ζG ρ
    hδ2 hζ0 hζ hΛ _ hGr hE _ _ (fun i => (D i : ℝ)) hAt hLLi (fun i => (dh i : ℝ)) hρ0 hdh
    (fun k p' => ∑ i, ((dh k * Li k i : ℚ) : ℝ) * y i p')
    (fun k p => by simp only [Matrix.map_apply, Rat.cast_mul])
  have h3 : 0 ≤ 2 * ζG / (δ : ℝ) ^ 2 := by positivity
  refine ⟨fun x => (h1 x).trans ?_, fun f => (h2 f).trans ?_⟩
  · have h4 : 0 ≤ 4 * ζG / (δ : ℝ) ^ 2 := by positivity
    exact mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun k _ => sq_nonneg _)
  · refine mul_le_mul_of_nonneg_right ?_ (ldl_whiten_wsq_nonneg μ hμ f)
    have h4 : 0 ≤ ρ * (2 * ζG / (δ : ℝ) ^ 2) := mul_nonneg hρ0 h3
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) 2

/-- **Node CN-C3**, in the form `P_ldl_whiten` of `citnDefsNodes.lean`. -/
theorem ldl_whiten : P_ldl_whiten := @ldl_whiten_proof

end LdlWhiten

end CritFPTAS.CITN.N
