import CritFPTAS.citnDefsNodes

/-!
# citn node `nys_resid` (Node CN-C2: contact.md Lemma 7 (4), the Nyström residual)

Frozen statement: `lean/CritFPTAS/CITNNodes.lean`, theorem `CritFPTAS.CITN.nys_resid` (v1); its
type is `P_nys_resid` (`citnDefsNodes.lean`).  Proved here as `N.nys_resid_proof` (verbatim type)
and `N.nys_resid : P_nys_resid`, assuming **no** other node (the allowed `nys_contr` is not used:
the contraction is reproved below in a few lines, `nysResid_contr`, which is `P_nys_contr` up to
the order of the implicit `m`).  Helper names carry the prefix `nysResid_` (no clash with the other
node files of namespace `CritFPTAS.CITN.N`).

Source (contact.md Lemma 7): "`K = VV^*` and `K₀ = K₀^*`, and suppose `‖K − K₀‖_HS ≤ δ₁`. Let
`Y : ℝ^m → 𝓗` (columns `y_i`), let `C = diag(c_i)` with `0 < c_i ≤ 1`, and suppose
`‖YCY^* − K₀²‖_HS ≤ δ₂`. Put `G = Y^*Y`, `Λ = δ²C^{-1}`, `Π = Y(G+Λ)^{-1}Y^*` and `R = I − Π`.
*Conclusion.* … 4. `‖RV‖² ≤ (δ₂ + δ²/4)^{1/2} + δ₁`."

## Proof (elementary; no spectral theorem, no push-through identity)

Write `⟨f,g⟩ = Σ μ f g`, `‖f‖² = wsq μ f`, `Q_A(h) = ⟨h, A h⟩ = Σ_{p,q} μ_p μ_q h_p A(p,q) h_q`.
Let `S = G + diag Λ` (`Λ_i = δ²/c_i > 0`).  `S` is invertible (`x ⬝ Sx = ‖Yx‖² + Σ Λ_i x_i² > 0`
for `x ≠ 0`).  For `f` put `w = Y^*f`, `z = S⁻¹ w`; then `Πf = Yz`, `Sz = w`, and with
`g = z ⬝ Gz = ‖Πf‖² ≥ 0`, `l = Σ Λ_i z_i² ≥ 0`, `F = ‖f‖²`:

1. `⟨Πf, f⟩ = z ⬝ w = g + l`, so `‖Rf‖² = F − 2(g+l) + g ≤ F` (Lemma 7 (1), `nysResid_contr`).
2. `Y^*(Rf) = w − Gz = Λz`, so `Q_T(Rf) = Σ c_i (Λ_i z_i)² = δ² l` (`T = YCY^*`), and
   Cauchy–Schwarz `(g+l)² = ⟨Πf,f⟩² ≤ g F` with AM–GM `4gl ≤ (g+l)²` gives `4l ≤ F`; hence
   `Q_T(Rf) ≤ δ²F/4` (this is `RTR ⪯ δ²/4`, `nysResid_T_le`).
3. `R` is self-adjoint (`S` is symmetric; `nysResid_selfadj`).
4. HS bound: `|Q_A(h)| ≤ ‖A‖_HS ‖h‖²` (weighted Cauchy–Schwarz on `ι × ι`, `nysResid_qf_abs_le`).
5. For `h = Rf`: `Σ_S ⟨v_S,h⟩² = Q_K(h) ≤ Q_{K₀}(h) + δ₁‖h‖²`; `Q_{K₀}(h) = ⟨h, K₀h⟩ ≤ ‖h‖‖K₀h‖`
   and `‖K₀h‖² = Q_{K₀²}(h) ≤ Q_T(h) + δ₂‖h‖² ≤ (δ₂ + δ²/4)F`; with `‖h‖² ≤ F` this gives
   `Σ_S ⟨v_S, Rf⟩² ≤ B F`, `B = √(δ₂+δ²/4) + δ₁` (`nysResid_main_bound`; this is `‖V^*R‖² ≤ B`).
6. Duality (`‖RV‖ = ‖V^*R‖`): for `g = R(Va)`, `‖g‖² = ⟨g, R Va⟩ = ⟨Rg, Va⟩ = Σ_S a_S ⟨v_S, Rg⟩
   ≤ ‖a‖ (B‖g‖²)^{1/2}`, hence `‖g‖² ≤ B‖a‖²` (`nysResid_dual`).

The hypothesis `c_i ≤ 1` is not needed for (4) (it is used elsewhere in Lemma 7).

## Reuse

Mathlib: `Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul` (weighted Cauchy–Schwarz),
`Finset.sum_mul_sq_le_sq_mul_sq`, `Finset.sum_mul_sum`, `Finset.sum_comm`, `Fintype.sum_prod_type`,
`abs_le_of_sq_le_sq`, `abs_le`, `Matrix.exists_mulVec_eq_zero_iff`, `Matrix.mul_nonsing_inv`,
`Matrix.mulVec_mulVec`, `Matrix.one_mulVec`, `Matrix.add_mulVec`, `Matrix.mulVec_diagonal`,
`Matrix.dotProduct_mulVec`, `Matrix.vecMul_transpose`, `Matrix.transpose_add`,
`Matrix.diagonal_transpose`, `dotProduct_comm`, `dotProduct_add`, `dotProduct_zero`,
`isUnit_iff_ne_zero`, `Finset.sum_eq_zero_iff_of_nonneg`.  Negative searches: no weighted-`L²` lemmas on
`wsq`/`wip`/`hsSq` in CritFPTAS (they are new in `CITNSem`), none in CriticalCounting; no
Woodbury/push-through lemma in Mathlib (not needed by this route).
-/

namespace CritFPTAS.CITN.N

open CritFPTAS CritFPTAS.CITN
open scoped Matrix

universe u v

section NysResid

variable {ι : Type*} [Fintype ι]

/-- The quadratic form `⟨h, A h⟩_μ = Σ_{p,q} μ_p μ_q h_p A(p,q) h_q` of the operator with kernel
`A` on `L²(μ)`. -/
noncomputable def nysResid_qf (μ : ι → ℝ) (A : ι → ι → ℝ) (h : ι → ℝ) : ℝ :=
  ∑ p, ∑ q, μ p * μ q * h p * A p q * h q

theorem nysResid_wsq_nonneg {μ : ι → ℝ} (hμ : ∀ p, 0 ≤ μ p) (f : ι → ℝ) : 0 ≤ wsq μ f :=
  Finset.sum_nonneg fun p _ => mul_nonneg (hμ p) (sq_nonneg _)

theorem nysResid_wsq_eq_wip (μ : ι → ℝ) (f : ι → ℝ) : wsq μ f = wip μ f f := by
  unfold wsq wip
  exact Finset.sum_congr rfl fun p _ => by ring

theorem nysResid_wip_comm (μ : ι → ℝ) (f g : ι → ℝ) : wip μ f g = wip μ g f := by
  unfold wip
  exact Finset.sum_congr rfl fun p _ => by ring

theorem nysResid_wip_sub (μ : ι → ℝ) (f g h : ι → ℝ) :
    wip μ f (fun p => g p - h p) = wip μ f g - wip μ f h := by
  unfold wip
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun p _ => by ring

/-- Weighted Cauchy–Schwarz in `L²(μ)`. -/
theorem nysResid_wip_sq_le {μ : ι → ℝ} (hμ : ∀ p, 0 ≤ μ p) (f g : ι → ℝ) :
    wip μ f g ^ 2 ≤ wsq μ f * wsq μ g := by
  unfold wip wsq
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun p _ => mul_nonneg (hμ p) (sq_nonneg _))
    (fun p _ => mul_nonneg (hμ p) (sq_nonneg _)) (fun p _ => le_of_eq (by ring))

/-- `‖f − u‖² = ‖f‖² − 2⟨u, f⟩ + ‖u‖²`. -/
theorem nysResid_wsq_sub (μ : ι → ℝ) (f u : ι → ℝ) :
    wsq μ (fun p => f p - u p) = wsq μ f - 2 * wip μ u f + wsq μ u := by
  unfold wsq wip
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => by ring

/-- Hilbert–Schmidt bound for the quadratic form, squared: `Q_A(h)² ≤ ‖A‖²_HS ‖h‖⁴`. -/
theorem nysResid_qf_sq_le {μ : ι → ℝ} (hμ : ∀ p, 0 ≤ μ p) (A : ι → ι → ℝ) (h : ι → ℝ) :
    nysResid_qf μ A h ^ 2 ≤ hsSq μ A * wsq μ h ^ 2 := by
  have e1 : nysResid_qf μ A h = ∑ x : ι × ι, μ x.1 * μ x.2 * h x.1 * A x.1 x.2 * h x.2 := by
    simp only [nysResid_qf, Fintype.sum_prod_type]
  have e2 : hsSq μ A = ∑ x : ι × ι, μ x.1 * μ x.2 * A x.1 x.2 ^ 2 := by
    simp only [hsSq, Fintype.sum_prod_type]
  have e3 : wsq μ h ^ 2 = ∑ x : ι × ι, μ x.1 * μ x.2 * (h x.1 ^ 2 * h x.2 ^ 2) := by
    rw [wsq, sq, Finset.sum_mul_sum]
    simp only [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  rw [e1, e2, e3]
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun x _ => ?_) (fun x _ => ?_)
    (fun x _ => le_of_eq (by ring))
  · exact mul_nonneg (mul_nonneg (hμ _) (hμ _)) (sq_nonneg _)
  · exact mul_nonneg (mul_nonneg (hμ _) (hμ _)) (mul_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Hilbert–Schmidt bound: `‖A‖_HS ≤ e ⇒ |Q_A(h)| ≤ e ‖h‖²`. -/
theorem nysResid_qf_abs_le {μ : ι → ℝ} (hμ : ∀ p, 0 ≤ μ p) (A : ι → ι → ℝ) (h : ι → ℝ) (e : ℝ)
    (he : 0 ≤ e) (hA : hsSq μ A ≤ e ^ 2) : |nysResid_qf μ A h| ≤ e * wsq μ h := by
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg he (nysResid_wsq_nonneg hμ h))
  calc nysResid_qf μ A h ^ 2 ≤ hsSq μ A * wsq μ h ^ 2 := nysResid_qf_sq_le hμ A h
    _ ≤ e ^ 2 * wsq μ h ^ 2 := by gcongr
    _ = (e * wsq μ h) ^ 2 := by ring

theorem nysResid_qf_sub (μ : ι → ℝ) (A B : ι → ι → ℝ) (h : ι → ℝ) :
    nysResid_qf μ (fun p q => A p q - B p q) h = nysResid_qf μ A h - nysResid_qf μ B h := by
  unfold nysResid_qf
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun q _ => by ring

/-- The quadratic form of a sum of weighted rank-one kernels. -/
theorem nysResid_qf_rank {κ : Type*} [Fintype κ] (μ : ι → ℝ) (c : κ → ℝ) (u : κ → ι → ℝ)
    (h : ι → ℝ) :
    nysResid_qf μ (fun p q => ∑ S, c S * u S p * u S q) h = ∑ S, c S * wip μ (u S) h ^ 2 := by
  calc nysResid_qf μ (fun p q => ∑ S, c S * u S p * u S q) h
      = ∑ p, ∑ q, ∑ S, c S * (μ p * u S p * h p) * (μ q * u S q * h q) := by
        unfold nysResid_qf
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun S _ => by ring
    _ = ∑ p, ∑ S, ∑ q, c S * (μ p * u S p * h p) * (μ q * u S q * h q) :=
        Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ = ∑ S, ∑ p, ∑ q, c S * (μ p * u S p * h p) * (μ q * u S q * h q) := Finset.sum_comm
    _ = ∑ S, c S * wip μ (u S) h ^ 2 := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [wip, sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ => by ring

theorem nysResid_qf_gram {κ : Type*} [Fintype κ] (μ : ι → ℝ) (u : κ → ι → ℝ) (h : ι → ℝ) :
    nysResid_qf μ (fun p q => ∑ S, u S p * u S q) h = ∑ S, wip μ (u S) h ^ 2 := by
  have := nysResid_qf_rank μ (fun _ => (1 : ℝ)) u h
  simp only [one_mul] at this
  exact this

/-- `⟨h, K₀² h⟩ = ‖K₀ h‖²` for a symmetric kernel `K₀` (`(K₀h)(r) = Σ_q μ_q K₀(r,q) h_q`). -/
theorem nysResid_qf_sqker (μ : ι → ℝ) (K₀ : ι → ι → ℝ) (hK₀ : ∀ p q, K₀ p q = K₀ q p)
    (h : ι → ℝ) :
    nysResid_qf μ (fun p q => ∑ r, μ r * K₀ p r * K₀ r q) h =
      wsq μ (fun r => ∑ q, μ q * K₀ r q * h q) := by
  have hk : (fun p q => ∑ r, μ r * K₀ p r * K₀ r q) = (fun p q => ∑ r, μ r * K₀ r p * K₀ r q) := by
    funext p q
    exact Finset.sum_congr rfl fun r _ => by rw [hK₀ p r]
  rw [hk, nysResid_qf_rank]
  unfold wsq wip
  exact Finset.sum_congr rfl fun r _ => rfl

/-- `Q_{K₀}(h) = ⟨h, K₀ h⟩`. -/
theorem nysResid_qf_eq_wip (μ : ι → ℝ) (A : ι → ι → ℝ) (h : ι → ℝ) :
    nysResid_qf μ A h = wip μ h (fun r => ∑ q, μ q * A r q * h q) := by
  unfold nysResid_qf wip
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ => by ring

/-! ### Linear combinations -/

/-- `⟨Σ_i z_i y_i, f⟩ = Σ_i z_i ⟨y_i, f⟩`. -/
theorem nysResid_wip_lin {κ : Type*} [Fintype κ] (μ : ι → ℝ) (y : κ → ι → ℝ) (z : κ → ℝ)
    (f : ι → ℝ) : wip μ (fun p => ∑ i, y i p * z i) f = ∑ i, z i * wip μ (y i) f := by
  unfold wip
  calc ∑ p, μ p * (∑ i, y i p * z i) * f p = ∑ p, ∑ i, z i * (μ p * y i p * f p) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i, ∑ p, z i * (μ p * y i p * f p) := Finset.sum_comm
    _ = ∑ i, z i * ∑ p, μ p * y i p * f p := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]

/-- `⟨Σ_S a_S v_S, f⟩ = Σ_S a_S ⟨v_S, f⟩`. -/
theorem nysResid_wip_lin' {κ : Type*} [Fintype κ] (μ : ι → ℝ) (v : κ → ι → ℝ) (a : κ → ℝ)
    (f : ι → ℝ) : wip μ (fun p => ∑ S, a S * v S p) f = ∑ S, a S * wip μ (v S) f := by
  have e : (fun p => ∑ S, a S * v S p) = (fun p => ∑ S, v S p * a S) := by
    funext p; exact Finset.sum_congr rfl fun S _ => mul_comm _ _
  rw [e, nysResid_wip_lin]

variable {m : ℕ}

/-- `Y^*(Yz) = Gz`. -/
theorem nysResid_wip_col_lin (μ : ι → ℝ) (y : Fin m → ι → ℝ) (z : Fin m → ℝ) (k : Fin m) :
    wip μ (y k) (fun p => ∑ i, y i p * z i) = (gramM μ y *ᵥ z) k := by
  rw [nysResid_wip_comm, nysResid_wip_lin]
  simp only [Matrix.mulVec, dotProduct, gramM]
  exact Finset.sum_congr rfl fun i _ => by rw [nysResid_wip_comm μ (y i) (y k)]; ring

/-- `‖Yz‖² = z ⬝ Gz`. -/
theorem nysResid_wsq_lin (μ : ι → ℝ) (y : Fin m → ι → ℝ) (z : Fin m → ℝ) :
    wsq μ (fun p => ∑ i, y i p * z i) = z ⬝ᵥ (gramM μ y *ᵥ z) := by
  rw [nysResid_wsq_eq_wip, nysResid_wip_lin]
  simp only [dotProduct]
  exact Finset.sum_congr rfl fun i _ => by rw [nysResid_wip_col_lin]

theorem nysResid_gram_transpose (μ : ι → ℝ) (y : Fin m → ι → ℝ) : (gramM μ y)ᵀ = gramM μ y := by
  funext i k
  simp only [Matrix.transpose_apply, gramM]
  exact nysResid_wip_comm μ (y k) (y i)

/-! ### The regularized Nyström projection -/

/-- `G + diag Λ` is invertible for `μ ≥ 0`, `Λ > 0`. -/
theorem nysResid_det (μ : ι → ℝ) (hμ : ∀ p, 0 ≤ μ p) (y : Fin m → ι → ℝ) (Λ : Fin m → ℝ)
    (hΛ : ∀ i, 0 < Λ i) : IsUnit (gramM μ y + Matrix.diagonal Λ).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  apply hx0
  have h0 : x ⬝ᵥ ((gramM μ y + Matrix.diagonal Λ) *ᵥ x) = 0 := by rw [hx, dotProduct_zero]
  rw [Matrix.add_mulVec, dotProduct_add, ← nysResid_wsq_lin] at h0
  have hd : x ⬝ᵥ (Matrix.diagonal Λ *ᵥ x) = ∑ i, Λ i * x i ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hd] at h0
  have hW := nysResid_wsq_nonneg hμ (fun p => ∑ i, y i p * x i)
  have hpos : ∀ i ∈ Finset.univ, 0 ≤ Λ i * x i ^ 2 := fun i _ => mul_nonneg (hΛ i).le (sq_nonneg _)
  have hs : ∑ i, Λ i * x i ^ 2 = 0 := by
    have := Finset.sum_nonneg hpos
    linarith
  rw [Finset.sum_eq_zero_iff_of_nonneg hpos] at hs
  funext i
  have hi := hs i (Finset.mem_univ i)
  rcases mul_eq_zero.mp hi with h | h
  · exact absurd h (hΛ i).ne'
  · simpa using h

/-- The coefficient vector `z = (G + Λ)⁻¹ Y^* f` of `Πf = Yz`. -/
noncomputable def nysResid_z (μ : ι → ℝ) (y : Fin m → ι → ℝ) (Λ : Fin m → ℝ) (f : ι → ℝ) :
    Fin m → ℝ :=
  (gramM μ y + Matrix.diagonal Λ)⁻¹ *ᵥ fun k => wip μ (y k) f

theorem nysResid_proj_eq (μ : ι → ℝ) (y : Fin m → ι → ℝ) (Λ : Fin m → ℝ) (f : ι → ℝ) :
    nysProj μ y Λ f = fun p => ∑ i, y i p * nysResid_z μ y Λ f i := by
  funext p
  simp only [nysProj, nysResid_z, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- `(G + Λ) z = Y^* f`. -/
theorem nysResid_Sz (μ : ι → ℝ) (hμ : ∀ p, 0 ≤ μ p) (y : Fin m → ι → ℝ) (Λ : Fin m → ℝ)
    (hΛ : ∀ i, 0 < Λ i) (f : ι → ℝ) :
    (gramM μ y + Matrix.diagonal Λ) *ᵥ nysResid_z μ y Λ f = fun k => wip μ (y k) f := by
  rw [nysResid_z, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (nysResid_det μ hμ y Λ hΛ),
    Matrix.one_mulVec]

/-- Componentwise: `⟨y_k, f⟩ = (Gz)_k + Λ_k z_k`. -/
theorem nysResid_w_eq (μ : ι → ℝ) (hμ : ∀ p, 0 ≤ μ p) (y : Fin m → ι → ℝ) (Λ : Fin m → ℝ)
    (hΛ : ∀ i, 0 < Λ i) (f : ι → ℝ) (k : Fin m) :
    wip μ (y k) f = (gramM μ y *ᵥ nysResid_z μ y Λ f) k + Λ k * nysResid_z μ y Λ f k := by
  have := congrFun (nysResid_Sz μ hμ y Λ hΛ f) k
  rw [Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal] at this
  exact this.symm

/-- `⟨Πf, f⟩ = z ⬝ Gz + Σ Λ_i z_i²`. -/
theorem nysResid_wip_proj (μ : ι → ℝ) (hμ : ∀ p, 0 ≤ μ p) (y : Fin m → ι → ℝ) (Λ : Fin m → ℝ)
    (hΛ : ∀ i, 0 < Λ i) (f : ι → ℝ) :
    wip μ (nysProj μ y Λ f) f =
      nysResid_z μ y Λ f ⬝ᵥ (gramM μ y *ᵥ nysResid_z μ y Λ f) +
        ∑ i, Λ i * nysResid_z μ y Λ f i ^ 2 := by
  rw [nysResid_proj_eq, nysResid_wip_lin]
  simp only [nysResid_w_eq μ hμ y Λ hΛ f, dotProduct, mul_add, Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `z ⬝ Gz ≥ 0`. -/
theorem nysResid_zGz_nonneg (μ : ι → ℝ) (hμ : ∀ p, 0 ≤ μ p) (y : Fin m → ι → ℝ) (z : Fin m → ℝ) :
    0 ≤ z ⬝ᵥ (gramM μ y *ᵥ z) := by
  rw [← nysResid_wsq_lin]
  exact nysResid_wsq_nonneg hμ _

/-- Lemma 7 (1): `‖(1 − Π)f‖² ≤ ‖f‖²` (from the exact identity
`‖(1 − Π)f‖² = ‖f‖² − z ⬝ Gz − 2 Σ Λ_i z_i²`). -/
theorem nysResid_contr (μ : ι → ℝ) (hμ : ∀ p, 0 ≤ μ p) (y : Fin m → ι → ℝ) (Λ : Fin m → ℝ)
    (hΛ : ∀ i, 0 < Λ i) (f : ι → ℝ) :
    wsq μ (fun p => f p - nysProj μ y Λ f p) ≤ wsq μ f := by
  rw [nysResid_wsq_sub, nysResid_wip_proj μ hμ y Λ hΛ f, nysResid_proj_eq, nysResid_wsq_lin]
  have hg := nysResid_zGz_nonneg μ hμ y (nysResid_z μ y Λ f)
  have hl : 0 ≤ ∑ i, Λ i * nysResid_z μ y Λ f i ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hΛ i).le (sq_nonneg _)
  linarith

/-- `Y^*(Rf) = Λ z`. -/
theorem nysResid_wip_resid (μ : ι → ℝ) (hμ : ∀ p, 0 ≤ μ p) (y : Fin m → ι → ℝ) (Λ : Fin m → ℝ)
    (hΛ : ∀ i, 0 < Λ i) (f : ι → ℝ) (k : Fin m) :
    wip μ (y k) (fun p => f p - nysProj μ y Λ f p) = Λ k * nysResid_z μ y Λ f k := by
  rw [nysResid_wip_sub, nysResid_w_eq μ hμ y Λ hΛ f k, nysResid_proj_eq, nysResid_wip_col_lin]
  ring

/-- AM–GM step: `(g + l)² ≤ g F` with `g, l, F ≥ 0` forces `4l ≤ F`. -/
theorem nysResid_amgm (g l F : ℝ) (hg : 0 ≤ g) (hl : 0 ≤ l) (hF : 0 ≤ F)
    (h : (g + l) ^ 2 ≤ g * F) : 4 * l ≤ F := by
  rcases hg.eq_or_lt with h0 | hpos
  · rw [← h0] at h
    have : l = 0 := by nlinarith
    rw [this]; linarith
  · by_contra hne
    have hlt : F < 4 * l := not_le.mp hne
    nlinarith [sq_nonneg (g - l), mul_pos hpos (sub_pos.mpr hlt)]

/-- `RTR ⪯ δ²/4` (Lemma 7 proof, AM–GM): `Σ c_i ⟨y_i, Rf⟩² ≤ (δ²/4) ‖f‖²` when `c_i Λ_i = δ²`. -/
theorem nysResid_T_le (μ : ι → ℝ) (hμ : ∀ p, 0 ≤ μ p) (y : Fin m → ι → ℝ) (Λ : Fin m → ℝ)
    (hΛ : ∀ i, 0 < Λ i) (c : Fin m → ℝ) (δ : ℝ) (hcΛ : ∀ i, c i * Λ i = δ ^ 2) (f : ι → ℝ) :
    ∑ i, c i * wip μ (y i) (fun p => f p - nysProj μ y Λ f p) ^ 2 ≤ δ ^ 2 / 4 * wsq μ f := by
  have hT : ∑ i, c i * wip μ (y i) (fun p => f p - nysProj μ y Λ f p) ^ 2 =
      δ ^ 2 * ∑ i, Λ i * nysResid_z μ y Λ f i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [nysResid_wip_resid μ hμ y Λ hΛ f i, ← hcΛ i]
    ring
  have hg := nysResid_zGz_nonneg μ hμ y (nysResid_z μ y Λ f)
  have hl : 0 ≤ ∑ i, Λ i * nysResid_z μ y Λ f i ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hΛ i).le (sq_nonneg _)
  have hF := nysResid_wsq_nonneg hμ f
  -- Cauchy–Schwarz: `(g + l)² = ⟨Πf, f⟩² ≤ ‖Πf‖² ‖f‖² = g ‖f‖²`
  have hCS := nysResid_wip_sq_le hμ (nysProj μ y Λ f) f
  rw [nysResid_wip_proj μ hμ y Λ hΛ f, nysResid_proj_eq, nysResid_wsq_lin] at hCS
  have h4 := nysResid_amgm _ _ _ hg hl hF hCS
  rw [hT]
  have := mul_le_mul_of_nonneg_left h4 (sq_nonneg δ)
  linarith

/-- `R` is self-adjoint in `L²(μ)`. -/
theorem nysResid_selfadj (μ : ι → ℝ) (hμ : ∀ p, 0 ≤ μ p) (y : Fin m → ι → ℝ) (Λ : Fin m → ℝ)
    (hΛ : ∀ i, 0 < Λ i) (g h : ι → ℝ) :
    wip μ g (fun p => h p - nysProj μ y Λ h p) = wip μ (fun p => g p - nysProj μ y Λ g p) h := by
  rw [nysResid_wip_sub, nysResid_wip_comm μ (fun p => g p - nysProj μ y Λ g p), nysResid_wip_sub,
    nysResid_wip_comm μ h g]
  congr 1
  rw [nysResid_wip_comm μ g, nysResid_wip_comm μ h, nysResid_proj_eq μ y Λ h, nysResid_proj_eq μ y Λ g,
    nysResid_wip_lin, nysResid_wip_lin]
  -- `z_h ⬝ (S z_g) = z_g ⬝ (S z_h)` with `S = G + diag Λ` symmetric
  have eg : (fun i => wip μ (y i) g) = (gramM μ y + Matrix.diagonal Λ) *ᵥ nysResid_z μ y Λ g :=
    (nysResid_Sz μ hμ y Λ hΛ g).symm
  have eh : (fun i => wip μ (y i) h) = (gramM μ y + Matrix.diagonal Λ) *ᵥ nysResid_z μ y Λ h :=
    (nysResid_Sz μ hμ y Λ hΛ h).symm
  have hsym : (gramM μ y + Matrix.diagonal Λ)ᵀ = gramM μ y + Matrix.diagonal Λ := by
    rw [Matrix.transpose_add, nysResid_gram_transpose, Matrix.diagonal_transpose]
  change nysResid_z μ y Λ h ⬝ᵥ (fun i => wip μ (y i) g) = nysResid_z μ y Λ g ⬝ᵥ (fun i => wip μ (y i) h)
  rw [eg, eh, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hsym, dotProduct_comm]

/-! ### The two halves of the proof -/

/-- Step 5 (`‖V^*R‖² ≤ B`), abstract form: for any `h` with `‖h‖² ≤ F` and `Q_T(h) ≤ δ²F/4`,
`Σ_S ⟨v_S, h⟩² ≤ (s + δ₁) F` where `s² = δ₂ + δ²/4`. -/
theorem nysResid_main_bound {σ : Type*} [Fintype σ] (μ : ι → ℝ) (hμ : ∀ p, 0 ≤ μ p)
    (v : σ → ι → ℝ) (K₀ : ι → ι → ℝ) (hK₀ : ∀ p q, K₀ p q = K₀ q p)
    (y : Fin m → ι → ℝ) (c : Fin m → ℝ) (δ δ₁ δ₂ s : ℝ) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (hs0 : 0 ≤ s) (hs2 : s ^ 2 = δ₂ + δ ^ 2 / 4)
    (h1 : hsSq μ (fun p q => ∑ S, v S p * v S q - K₀ p q) ≤ δ₁ ^ 2)
    (h2 : hsSq μ (fun p q => ∑ i, c i * y i p * y i q - ∑ r, μ r * K₀ p r * K₀ r q) ≤ δ₂ ^ 2)
    (h f : ι → ℝ) (hh : wsq μ h ≤ wsq μ f)
    (hT : ∑ i, c i * wip μ (y i) h ^ 2 ≤ δ ^ 2 / 4 * wsq μ f) :
    ∑ S, wip μ (v S) h ^ 2 ≤ (s + δ₁) * wsq μ f := by
  have hF := nysResid_wsq_nonneg hμ f
  -- `Q_K(h) = Q_{K₀}(h) + Q_{K−K₀}(h)` and `Q_{K−K₀}(h) ≤ δ₁ ‖h‖²`
  have eK : ∑ S, wip μ (v S) h ^ 2 =
      nysResid_qf μ K₀ h + nysResid_qf μ (fun p q => ∑ S, v S p * v S q - K₀ p q) h := by
    rw [nysResid_qf_sub, nysResid_qf_gram]; ring
  have hK1 := (abs_le.mp (nysResid_qf_abs_le hμ _ h δ₁ hδ₁ h1)).2
  -- `‖K₀ h‖² = Q_{K₀²}(h) = Q_T(h) − Q_{T−K₀²}(h) ≤ (δ₂ + δ²/4) ‖f‖²`
  have hk : wsq μ (fun r => ∑ q, μ q * K₀ r q * h q) ≤ (δ₂ + δ ^ 2 / 4) * wsq μ f := by
    have e2 : wsq μ (fun r => ∑ q, μ q * K₀ r q * h q) =
        nysResid_qf μ (fun p q => ∑ i, c i * y i p * y i q) h -
          nysResid_qf μ (fun p q => ∑ i, c i * y i p * y i q - ∑ r, μ r * K₀ p r * K₀ r q) h := by
      rw [nysResid_qf_sub, ← nysResid_qf_sqker μ K₀ hK₀ h]; ring
    have hT' : nysResid_qf μ (fun p q => ∑ i, c i * y i p * y i q) h ≤ δ ^ 2 / 4 * wsq μ f := by
      rw [nysResid_qf_rank]; exact hT
    have hK2 := (abs_le.mp (nysResid_qf_abs_le hμ _ h δ₂ hδ₂ h2)).1
    have := mul_le_mul_of_nonneg_left hh hδ₂
    rw [e2]
    linarith
  -- `Q_{K₀}(h) = ⟨h, K₀ h⟩ ≤ ‖h‖ ‖K₀ h‖ ≤ s ‖f‖²`
  have hK0 : nysResid_qf μ K₀ h ≤ s * wsq μ f := by
    rw [nysResid_qf_eq_wip]
    refine (abs_le.mp (abs_le_of_sq_le_sq ?_ (mul_nonneg hs0 hF))).2
    calc wip μ h (fun r => ∑ q, μ q * K₀ r q * h q) ^ 2
        ≤ wsq μ h * wsq μ (fun r => ∑ q, μ q * K₀ r q * h q) := nysResid_wip_sq_le hμ _ _
      _ ≤ wsq μ f * ((δ₂ + δ ^ 2 / 4) * wsq μ f) :=
          mul_le_mul hh hk (nysResid_wsq_nonneg hμ _) hF
      _ = (s * wsq μ f) ^ 2 := by rw [mul_pow, hs2]; ring
  have := mul_le_mul_of_nonneg_left hh hδ₁
  rw [eK]
  linarith

/-- Step 6 (duality `‖RV‖ = ‖V^*R‖`): if `Σ_S ⟨v_S, Rf⟩² ≤ B‖f‖²` for all `f` and
`⟨x, f⟩ = Σ_S a_S ⟨v_S, f⟩`, then `‖Rx‖² ≤ B Σ_S a_S²`. -/
theorem nysResid_dual {σ : Type*} [Fintype σ] (μ : ι → ℝ) (hμ : ∀ p, 0 ≤ μ p)
    (y : Fin m → ι → ℝ) (Λ : Fin m → ℝ) (hΛ : ∀ i, 0 < Λ i) (v : σ → ι → ℝ) (a : σ → ℝ)
    (B : ℝ) (hB : 0 ≤ B)
    (hmain : ∀ f : ι → ℝ,
      ∑ S, wip μ (v S) (fun p => f p - nysProj μ y Λ f p) ^ 2 ≤ B * wsq μ f)
    (x : ι → ℝ) (hx : ∀ f, wip μ x f = ∑ S, a S * wip μ (v S) f) :
    wsq μ (fun p => x p - nysProj μ y Λ x p) ≤ B * ∑ S, a S ^ 2 := by
  have hg0 := nysResid_wsq_nonneg hμ (fun p => x p - nysProj μ y Λ x p)
  have ha0 : 0 ≤ ∑ S, a S ^ 2 := Finset.sum_nonneg fun S _ => sq_nonneg _
  have hd : wsq μ (fun p => x p - nysProj μ y Λ x p) =
      ∑ S, a S * wip μ (v S) (fun p => (x p - nysProj μ y Λ x p) -
        nysProj μ y Λ (fun p => x p - nysProj μ y Λ x p) p) := by
    rw [nysResid_wsq_eq_wip, nysResid_selfadj μ hμ y Λ hΛ, nysResid_wip_comm, hx]
  have hsq : wsq μ (fun p => x p - nysProj μ y Λ x p) ^ 2 ≤
      (∑ S, a S ^ 2) * (B * wsq μ (fun p => x p - nysProj μ y Λ x p)) := by
    calc wsq μ (fun p => x p - nysProj μ y Λ x p) ^ 2
        = (∑ S, a S * wip μ (v S) (fun p => (x p - nysProj μ y Λ x p) -
            nysProj μ y Λ (fun p => x p - nysProj μ y Λ x p) p)) ^ 2 := by rw [← hd]
      _ ≤ (∑ S, a S ^ 2) * ∑ S, wip μ (v S) (fun p => (x p - nysProj μ y Λ x p) -
            nysProj μ y Λ (fun p => x p - nysProj μ y Λ x p) p) ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ (∑ S, a S ^ 2) * (B * wsq μ (fun p => x p - nysProj μ y Λ x p)) :=
          mul_le_mul_of_nonneg_left (hmain _) ha0
  rcases hg0.eq_or_lt with h0 | hpos
  · rw [← h0]; exact mul_nonneg hB ha0
  · have hmul : wsq μ (fun p => x p - nysProj μ y Λ x p) * wsq μ (fun p => x p - nysProj μ y Λ x p)
        ≤ (B * ∑ S, a S ^ 2) * wsq μ (fun p => x p - nysProj μ y Λ x p) := by
      nlinarith [hsq]
    exact le_of_mul_le_mul_right hmul hpos

end NysResid

/-- **Node CN-C2 (contact.md Lemma 7, Nyström residual)**, proved.  Verbatim the frozen statement
`CritFPTAS.CITN.nys_resid` (`CITNNodes.lean:71`); source: "`K = VV^*` and `K₀ = K₀^*`, and suppose
`‖K − K₀‖_HS ≤ δ₁`. … `‖YCY^* − K₀²‖_HS ≤ δ₂`. Put `G = Y^*Y`, `Λ = δ²C^{-1}`, `Π = Y(G+Λ)^{-1}Y^*`
and `R = I − Π`. *Conclusion.* … 4. `‖RV‖² ≤ (δ₂ + δ²/4)^{1/2} + δ₁`." -/
theorem nys_resid_proof {ι σ : Type*} [Fintype ι] [Fintype σ] (μ : ι → ℝ) (hμ : ∀ p, 0 ≤ μ p)
    (v : σ → ι → ℝ) (K₀ : ι → ι → ℝ) (hK₀ : ∀ p q, K₀ p q = K₀ q p) {m : ℕ}
    (y : Fin m → ι → ℝ) (c : Fin m → ℝ) (hc : ∀ i, 0 < c i ∧ c i ≤ 1) (δ δ₁ δ₂ : ℝ)
    (hδ : 0 < δ) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (h1 : hsSq μ (fun p q => ∑ S, v S p * v S q - K₀ p q) ≤ δ₁ ^ 2)
    (h2 : hsSq μ (fun p q => ∑ i, c i * y i p * y i q - ∑ r, μ r * K₀ p r * K₀ r q) ≤ δ₂ ^ 2)
    (a : σ → ℝ) :
    wsq μ (fun p => (∑ S, a S * v S p) -
        nysProj μ y (fun i => δ ^ 2 / c i) (fun p' => ∑ S, a S * v S p') p) ≤
      (Real.sqrt (δ₂ + δ ^ 2 / 4) + δ₁) * ∑ S, a S ^ 2 := by
  have hΛ : ∀ i, 0 < (fun i => δ ^ 2 / c i) i := fun i => div_pos (pow_pos hδ 2) (hc i).1
  have hcΛ : ∀ i, c i * (fun i => δ ^ 2 / c i) i = δ ^ 2 := fun i => by
    have := (hc i).1.ne'
    field_simp
  have hs0 : 0 ≤ Real.sqrt (δ₂ + δ ^ 2 / 4) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt (δ₂ + δ ^ 2 / 4) ^ 2 = δ₂ + δ ^ 2 / 4 :=
    Real.sq_sqrt (add_nonneg hδ₂ (div_nonneg (sq_nonneg δ) (by norm_num)))
  refine nysResid_dual μ hμ y (fun i => δ ^ 2 / c i) hΛ v a _ (add_nonneg hs0 hδ₁) (fun f => ?_)
    (fun p' => ∑ S, a S * v S p') (nysResid_wip_lin' μ v a)
  exact nysResid_main_bound μ hμ v K₀ hK₀ y c δ δ₁ δ₂ _ hδ₁ hδ₂ hs0 hs2 h1 h2 _ f
    (nysResid_contr μ hμ y _ hΛ f) (nysResid_T_le μ hμ y _ hΛ c δ hcΛ f)

/-- The frozen node statement, as the proposition `P_nys_resid` of `citnDefsNodes.lean`. -/
theorem nys_resid : P_nys_resid.{u, v} := @nys_resid_proof

end CritFPTAS.CITN.N
