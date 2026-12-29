import CritFPTAS.citnDefsNodes

/-!
# citn node `sub_nys` (Node CN-D: contact.md Lemma 9, the continuation is captured)

Frozen statement: `lean/CritFPTAS/CITNNodes.lean`, theorem `CritFPTAS.CITN.sub_nys` (v1, line 229);
its type is `P_sub_nys` (`citnDefsNodes.lean`, line 363).  Proved here with the frozen binders
written out verbatim, as `N.sub_nys_proof`, and in the node-file convention as `N.sub_nys :
P_sub_nys`.  `may_assume` is empty; no other node is used.

Source (contact.md Lemma 9 proof): "(I14) gives `c_S` with `Σθ^{-|S|}‖c_S‖² ≤ W₁` and
`errSq ≤ ε₁²` at dart `δ`. Write the approximant as `(V⊗1)c̃` with `c̃_S = θ^{-|S|/2}c_S`. `UU^*`
is self-adjoint … Bound `‖(1−UU^*)(b_j − (V⊗1)c̃)‖ ≤ (1+ρ')ε₁`. Bound
`‖((1 − UU^*)V ⊗ 1)c̃‖ ≤ ‖(1−UU^*)V‖·‖c̃‖`; tensoring with `id_E` preserves the operator norm."

## Proof

`Cθ` is the exponent of `I14.continuation_vector_decomp_T` at `θ` (root, `IntegT14Final.lean`).
Given the data, apply (I14) at every dart `δ` with `n = |V|` (`P.S.card ≤ |V|`), `ε = ε₁`, the
matrices `toTM M 𝔗.k` (contractions since every `M κ` is) and the suffix length `h − s`: this
gives `c δ` with `wNorm θ (c δ) ≤ W := ((|V|+2)/ε₁)^{Cθ}` and `errSq … δ (c δ) ≤ ε₁²`.
Put `c̃(δ,S) = θ^{-|S|/2} c δ S` and `A = Σ_y vD y ⊗ c̃ y` (the dart-block version of
`I4.approx_eq_vS`: on words with end dart `δ`, `A = approx (c δ)`).  Then, with `Π = UU* ⊗ id`
(`colProjE`, `= I4.wP` by `rfl`, self-adjoint by `I4.wP_selfadj`):

* `⟨b, (1−Π)Z⟩ = ⟨b − A, (1−Π)Z⟩ + ⟨(1−Π)A, Z⟩` (`sub_nys_split`);
* `‖b − A‖² = Σ_δ errSq … δ (c δ) ≤ N_D ε₁²` (`I4.liveMass_eq_sum_dartMass`);
* `‖(1−Π)Z‖² ≤ (1+ρ')²‖Z‖²`: the scalar hypothesis tensored with `E` (`sub_nys_resid_vec`, via a
  weighted version of `I4.vec_quad_le`, `sub_nys_vec_quad_le_w`);
* `‖(1−Π)A‖² ≤ β² Σ_y ‖c̃ y‖² ≤ β² N_D W`: the feature hypothesis tensored with `E`
  (`sub_nys_feat_vec`, `I4.vec_quad_le`) and `I4.wNorm_eq_vS`;
* Cauchy–Schwarz in `L²(lm; E)` (`I4.abs_sum_inner_le`).

## Reuse

`I14.continuation_vector_decomp_T` (IntegT14Final), `I4.approx_eq_vS`, `I4.wNorm_eq_vS`,
`I4.liveMass_eq_sum_dartMass`, `I4.dartMass`, `I4.vec_quad_le`, `I4.wP_selfadj`,
`I4.abs_sum_inner_le` (IntegT4Sub/IntegT4Spec/IntegT4Chain); `sub_nys_vec_quad_le_w` is
`I4.vec_quad_le` with a weighted right-hand side (same proof, adapted).  Mathlib
`stdOrthonormalBasis`, `OrthonormalBasis.sum_sq_inner_right`, `Fintype.sum_prod_type`,
`Real.sqrt_le_sqrt`, `Real.sqrt_mul`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.CITN.N

open Finset
open scoped RealInnerProductSpace
open CritFPTAS CritFPTAS.CITN

/-! ## Abstract weighted `L²` facts -/

section SubNysAbstract

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The kernel of `1 − UU*` on `L²(μ)`: `T(p,p') = 1{p = p'} − Σ_k u_k(p) μ(p') u_k(p')`. -/
noncomputable def sub_nys_T (μ : ι → ℝ) {m : ℕ} (u : Fin m → ι → ℝ) (p p' : ι) : ℝ :=
  (if p = p' then 1 else 0) - ∑ k, u k p * (μ p' * u k p')

theorem sub_nys_T_scalar (μ : ι → ℝ) {m : ℕ} (u : Fin m → ι → ℝ) (f : ι → ℝ) (p : ι) :
    f p - colProj μ u f p = ∑ p', sub_nys_T μ u p p' * f p' := by
  simp only [sub_nys_T, colProj, wip, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_mul, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p' _ => by ring

theorem sub_nys_T_vec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : ι → ℝ) {m : ℕ} (u : Fin m → ι → ℝ) (Z : ι → E) (p : ι) :
    Z p - colProjE μ u Z p = ∑ p', sub_nys_T μ u p p' • Z p' := by
  simp only [sub_nys_T, colProjE, sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_smul, Finset.smul_sum, smul_smul]
  congr 1
  exact Finset.sum_comm

/-- **`I4.vec_quad_le` with a weighted right-hand side**: a weighted quadratic bound for real
coefficient vectors holds for coefficients in any real inner-product space (orthonormal basis of
the span).  Same proof as `I4.vec_quad_le`. -/
theorem sub_nys_vec_quad_le_w {σ F : Type*} [Fintype σ] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (μ : ι → ℝ) (ν : σ → ℝ) (q : ι → σ → ℝ) (c : ℝ)
    (H : ∀ z : σ → ℝ, ∑ p, μ p * (∑ S, q p S * z S) ^ 2 ≤ c * ∑ S, ν S * z S ^ 2) (y : σ → F) :
    ∑ p, μ p * ‖∑ S, q p S • y S‖ ^ 2 ≤ c * ∑ S, ν S * ‖y S‖ ^ 2 := by
  set W : Submodule ℝ F := Submodule.span ℝ (Set.range y) with hW
  have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range y)
  let b := stdOrthonormalBasis ℝ W
  have hmem : ∀ S, y S ∈ W := fun S => Submodule.subset_span ⟨S, rfl⟩
  have key : ∀ x ∈ W, ‖x‖ ^ 2 = ∑ k, ⟪(b k : F), x⟫ ^ 2 := by
    intro x hx
    have := b.sum_sq_inner_right ⟨x, hx⟩
    rw [Submodule.coe_norm] at this
    rw [← this]
    rfl
  have hz : ∀ p, ∑ S, q p S • y S ∈ W := fun p =>
    Submodule.sum_mem _ fun S _ => Submodule.smul_mem _ _ (hmem S)
  calc ∑ p, μ p * ‖∑ S, q p S • y S‖ ^ 2
      = ∑ k, ∑ p, μ p * (∑ S, q p S * ⟪(b k : F), y S⟫) ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [key _ (hz p), Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [inner_sum]
        simp only [inner_smul_right]
    _ ≤ ∑ k, c * ∑ S, ν S * ⟪(b k : F), y S⟫ ^ 2 := Finset.sum_le_sum fun k _ => H _
    _ = c * ∑ S, ν S * ‖y S‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [key _ (hmem S), Finset.mul_sum]

/-- **`‖1 − UU*‖ ≤ ρ` tensored with `id_E`.** -/
theorem sub_nys_resid_vec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : ι → ℝ) {m : ℕ} (u : Fin m → ι → ℝ) (c : ℝ)
    (H : ∀ f : ι → ℝ, wsq μ (fun q => f q - colProj μ u f q) ≤ c * wsq μ f) (Z : ι → E) :
    ∑ p, μ p * ‖Z p - colProjE μ u Z p‖ ^ 2 ≤ c * ∑ p, μ p * ‖Z p‖ ^ 2 := by
  simp only [sub_nys_T_vec μ u Z]
  refine sub_nys_vec_quad_le_w μ μ (sub_nys_T μ u) c (fun z => ?_) Z
  calc ∑ p, μ p * (∑ S, sub_nys_T μ u p S * z S) ^ 2
      = wsq μ (fun q => z q - colProj μ u z q) := by
        unfold wsq
        refine Finset.sum_congr rfl fun p _ => ?_
        dsimp only
        rw [sub_nys_T_scalar μ u z p]
    _ ≤ c * wsq μ z := H z
    _ = c * ∑ S, μ S * z S ^ 2 := rfl

/-- **`‖(1 − UU*)V‖ ≤ β` tensored with `id_E`** (features `v`, coefficients `xt`). -/
theorem sub_nys_feat_vec {σ : Type*} [Fintype σ] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (μ : ι → ℝ) {m : ℕ} (u : Fin m → ι → ℝ) (v : σ → ι → ℝ) (c : ℝ)
    (H : ∀ x : σ → ℝ, wsq μ (fun q => ∑ y, x y * v y q -
        colProj μ u (fun q' => ∑ y, x y * v y q') q) ≤ c * ∑ y, x y ^ 2)
    (xt : σ → E) :
    ∑ p, μ p * ‖(∑ y, v y p • xt y) - colProjE μ u (fun q => ∑ y, v y q • xt y) p‖ ^ 2 ≤
      c * ∑ y, ‖xt y‖ ^ 2 := by
  have e : ∀ p, (∑ y, v y p • xt y) - colProjE μ u (fun q => ∑ y, v y q • xt y) p =
      ∑ y, (∑ p', sub_nys_T μ u p p' * v y p') • xt y := by
    intro p
    rw [sub_nys_T_vec μ u (fun q => ∑ y, v y q • xt y) p]
    simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  simp only [e]
  refine I4.vec_quad_le μ (fun p y => ∑ p', sub_nys_T μ u p p' * v y p') c (fun z => ?_) xt
  have e2 : ∀ q, (∑ y, z y * v y q) - colProj μ u (fun q' => ∑ y, z y * v y q') q =
      ∑ y, (∑ p', sub_nys_T μ u q p' * v y p') * z y := by
    intro q
    rw [sub_nys_T_scalar μ u (fun q' => ∑ y, z y * v y q') q]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun p' _ => by ring
  calc ∑ p, μ p * (∑ y, (∑ p', sub_nys_T μ u p p' * v y p') * z y) ^ 2
      = wsq μ (fun q => ∑ y, z y * v y q - colProj μ u (fun q' => ∑ y, z y * v y q') q) := by
        unfold wsq
        refine Finset.sum_congr rfl fun p _ => ?_
        dsimp only
        rw [e2 p]
    _ ≤ c * ∑ y, z y ^ 2 := H z

/-- **The splitting** `⟨b, (1−Π)Z⟩ = ⟨b − A, (1−Π)Z⟩ + ⟨(1−Π)A, Z⟩` (`Π = UU* ⊗ id` is
self-adjoint in `L²(μ; E)`: `colProjE = I4.wP`, `I4.wP_selfadj`). -/
theorem sub_nys_split {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : ι → ℝ) {m : ℕ} (u : Fin m → ι → ℝ) (b A Z : ι → E) :
    ∑ p, μ p * ⟪b p, Z p - colProjE μ u Z p⟫ =
      ∑ p, μ p * ⟪b p - A p, Z p - colProjE μ u Z p⟫ +
        ∑ p, μ p * ⟪A p - colProjE μ u A p, Z p⟫ := by
  have hsa : ∑ p, μ p * ⟪A p, colProjE μ u Z p⟫ = ∑ p, μ p * ⟪colProjE μ u A p, Z p⟫ :=
    I4.wP_selfadj μ u A Z
  have e1 : ∑ p, μ p * ⟪A p - colProjE μ u A p, Z p⟫ =
      ∑ p, μ p * ⟪A p, Z p⟫ - ∑ p, μ p * ⟪colProjE μ u A p, Z p⟫ := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [inner_sub_left, mul_sub]
  have e2 : ∑ p, μ p * ⟪b p, Z p - colProjE μ u Z p⟫ =
      ∑ p, μ p * ⟪b p - A p, Z p - colProjE μ u Z p⟫ +
        (∑ p, μ p * ⟪A p, Z p⟫ - ∑ p, μ p * ⟪A p, colProjE μ u Z p⟫) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
    ring
  rw [e2, e1, hsa]

/-- **The abstract bound of Lemma 9**: `|⟨b, (1−Π)Z⟩| ≤ (ρ e₁ + e₂)‖Z‖` from `‖b − A‖ ≤ e₁`,
`‖(1−Π)A‖ ≤ e₂` and `‖(1−Π)Z‖ ≤ ρ‖Z‖`. -/
theorem sub_nys_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : ι → ℝ) (hμ : ∀ p, 0 ≤ μ p) {m : ℕ} (u : Fin m → ι → ℝ) (b A Z : ι → E)
    (ρ e₁ e₂ : ℝ) (hρ : 0 ≤ ρ) (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂)
    (hbA : ∑ p, μ p * ‖b p - A p‖ ^ 2 ≤ e₁ ^ 2)
    (hA : ∑ p, μ p * ‖A p - colProjE μ u A p‖ ^ 2 ≤ e₂ ^ 2)
    (hZ : ∑ p, μ p * ‖Z p - colProjE μ u Z p‖ ^ 2 ≤ ρ ^ 2 * ∑ p, μ p * ‖Z p‖ ^ 2) :
    |∑ p, μ p * ⟪b p, Z p - colProjE μ u Z p⟫| ≤
      (ρ * e₁ + e₂) * Real.sqrt (∑ p, μ p * ‖Z p‖ ^ 2) := by
  rw [sub_nys_split μ u b A Z]
  have hNZ : 0 ≤ Real.sqrt (∑ p, μ p * ‖Z p‖ ^ 2) := Real.sqrt_nonneg _
  have t1 : |∑ p, μ p * ⟪b p - A p, Z p - colProjE μ u Z p⟫| ≤
      e₁ * (ρ * Real.sqrt (∑ p, μ p * ‖Z p‖ ^ 2)) := by
    refine (I4.abs_sum_inner_le μ hμ _ _).trans
      (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) he₁)
    · calc Real.sqrt (∑ p, μ p * ‖b p - A p‖ ^ 2) ≤ Real.sqrt (e₁ ^ 2) := Real.sqrt_le_sqrt hbA
        _ = e₁ := Real.sqrt_sq he₁
    · calc Real.sqrt (∑ p, μ p * ‖Z p - colProjE μ u Z p‖ ^ 2)
          ≤ Real.sqrt (ρ ^ 2 * ∑ p, μ p * ‖Z p‖ ^ 2) := Real.sqrt_le_sqrt hZ
        _ = ρ * Real.sqrt (∑ p, μ p * ‖Z p‖ ^ 2) := by
          rw [Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq hρ]
  have t2 : |∑ p, μ p * ⟪A p - colProjE μ u A p, Z p⟫| ≤
      e₂ * Real.sqrt (∑ p, μ p * ‖Z p‖ ^ 2) := by
    refine (I4.abs_sum_inner_le μ hμ _ _).trans (mul_le_mul_of_nonneg_right ?_ hNZ)
    calc Real.sqrt (∑ p, μ p * ‖A p - colProjE μ u A p‖ ^ 2) ≤ Real.sqrt (e₂ ^ 2) :=
          Real.sqrt_le_sqrt hA
      _ = e₂ := Real.sqrt_sq he₂
  calc _ ≤ |∑ p, μ p * ⟪b p - A p, Z p - colProjE μ u Z p⟫| +
        |∑ p, μ p * ⟪A p - colProjE μ u A p, Z p⟫| := abs_add_le _ _
    _ ≤ e₁ * (ρ * Real.sqrt (∑ p, μ p * ‖Z p‖ ^ 2)) +
        e₂ * Real.sqrt (∑ p, μ p * ‖Z p‖ ^ 2) := add_le_add t1 t2
    _ = (ρ * e₁ + e₂) * Real.sqrt (∑ p, μ p * ‖Z p‖ ^ 2) := by ring

end SubNysAbstract

/-! ## The walk objects -/

section SubNysWalk

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

theorem sub_nys_lm_nonneg (P : DirectedProblem V d) {s : ℕ} (w : Word d s) : 0 ≤ lm P w := by
  unfold lm
  split_ifs
  · unfold mass; positivity
  · exact le_rfl

/-- `lm` is the sum of the dart masses (`I4.liveMass_eq_sum_dartMass`). -/
theorem sub_nys_lm_eq (P : DirectedProblem V d) {s : ℕ} (w : Word d s) :
    lm P w = ∑ δ, I4.dartMass P δ w := by
  unfold lm
  exact I4.liveMass_eq_sum_dartMass P w

/-- **The dart-block approximant** `A = Σ_y vD y ⊗ c̃ y` agrees, on words with end dart `δ`, with
the (I14) approximant `approx (c δ)` (`I4.approx_eq_vS`). -/
theorem sub_nys_approx_eq (P : DirectedProblem V d) {θ : ℝ} (hθ : 0 < θ) {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : Option V × V → Finset (V × MoveType V d) → E) {s : ℕ} (δ : Option V × V)
    (q : Word d s) (hq : I14.endDart P q = some δ) :
    ∑ y : (Option V × V) × Finset (V × MoveType V d),
        vD P θ y q • ((Real.sqrt θ ^ y.2.card)⁻¹ • c y.1 y.2) = I14.approx P (c δ) q := by
  rw [I4.approx_eq_vS P hθ (c δ) q, Fintype.sum_prod_type, Finset.sum_eq_single δ]
  · refine Finset.sum_congr rfl fun S _ => ?_
    simp only [vD, hq, if_true]
  · intro δ' _ hne
    refine Finset.sum_eq_zero fun S _ => ?_
    have hn : ¬ (I14.endDart P q = some δ') := by
      rw [hq]
      intro h
      exact hne (Option.some_injective _ h).symm
    simp only [vD, hn, if_false, zero_smul]
  · intro hδ
    exact absurd (Finset.mem_univ δ) hδ

/-- **Node CN-D (contact.md Lemma 9, the continuation is captured), global over darts** — the
frozen statement `CritFPTAS.CITN.sub_nys` (`CITNNodes.lean:229`), binders verbatim.  Source:
"(I14) gives `c_S` with `Σθ^{-|S|}‖c_S‖² ≤ W₁` and `errSq ≤ ε₁²` at dart `δ`. Write the
approximant as `(V⊗1)c̃` with `c̃_S = θ^{-|S|/2}c_S` (`I4.approx_eq_vS`, `I4.wNorm_eq_vS`). `UU^*`
is self-adjoint … Bound `‖(1−UU^*)(b_j − (V⊗1)c̃)‖ ≤ (1+ρ')ε₁`. Bound
`‖((1 − UU^*)V ⊗ 1)c̃‖ ≤ ‖(1−UU^*)V‖·‖c̃‖`; tensoring with `id_E` preserves the operator norm
(`I4.vec_quad_le` pattern)."  The hypotheses are the scalar bounds `‖(1 − UU^*)V‖ ≤ β` (features
`vD`, all darts) and `‖1 − UU^*‖ ≤ 1 + ρ'`; `Cθ` is the (I14) exponent
(`I14.continuation_vector_decomp_T`, in the root). -/
theorem sub_nys_proof (hd : 2 ≤ d) (a CJ : ℝ) (k₀ : ℕ) (ha : 0 < a) (hCJ : 0 ≤ CJ) (θ : ℝ)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ Cθ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
      (𝔗 : PublicTable V d), TabConst a CJ k₀ 𝔗 →
      ∀ (h s r : ℕ) (u : Fin r → Word d s → ℝ) (β ρ' ε₁ : ℝ), 0 ≤ β → 0 ≤ ρ' → 0 < ε₁ → ε₁ ≤ 1 →
        (∀ x : (Option V × V) × Finset (V × MoveType V d) → ℝ,
          wsq (lm P) (fun q => ∑ y, x y * vD P θ y q -
              colProj (lm P) u (fun q' => ∑ y, x y * vD P θ y q') q) ≤ β ^ 2 * ∑ y, x y ^ 2) →
        (∀ f : Word d s → ℝ,
          wsq (lm P) (fun q => f q - colProj (lm P) u f q) ≤ (1 + ρ') ^ 2 * wsq (lm P) f) →
        SubAt P 𝔗 h s u
          ((1 + ρ') * Real.sqrt (Fintype.card (Option V × V)) * ε₁ +
            β * Real.sqrt (Fintype.card (Option V × V)) *
              Real.sqrt ((((Fintype.card V : ℝ) + 2) / ε₁) ^ Cθ)) := by
  obtain ⟨Cθ, hI14⟩ := I14.continuation_vector_decomp_T hd a CJ k₀ ha hCJ θ hθ0 hθ1
  refine ⟨Cθ, fun V _ _ P 𝔗 htc h s r u β ρ' ε₁ hβ hρ' hε hε1 Hβ Hρ => ?_⟩
  unfold SubAt
  intro E _ _ _ M v hM hv Z
  have hND0 : (0 : ℝ) ≤ (Fintype.card (Option V × V) : ℝ) := Nat.cast_nonneg _
  have hW0 : (0 : ℝ) ≤ (((Fintype.card V : ℝ) + 2) / ε₁) ^ Cθ := by positivity
  have hMt : ∀ t p c ℓ o, ‖toTM M 𝔗.k t p c ℓ o‖ ≤ 1 := fun _ _ _ _ _ => hM _
  -- (I14) at every dart
  have hc : ∀ δ : Option V × V, ∃ c : Finset (V × MoveType V d) → E,
      I14.wNorm θ c ≤ (((Fintype.card V : ℝ) + 2) / ε₁) ^ Cθ ∧
        I14.errSq P 𝔗 (toTM M 𝔗.k) v s (h - s) δ c ≤ ε₁ ^ 2 :=
    fun δ => hI14 V P (Fintype.card V) (Finset.card_le_univ _) 𝔗 htc E (toTM M 𝔗.k) v hMt hv
      s (h - s) δ ε₁ hε hε1
  choose c hcW hcE using hc
  -- the coefficients `c̃` and the approximant `A = (V ⊗ 1) c̃`
  set xt : (Option V × V) × Finset (V × MoveType V d) → E :=
    fun y => (Real.sqrt θ ^ y.2.card)⁻¹ • c y.1 y.2 with hxt_def
  set A : Word d s → E := fun q => ∑ y, vD P θ y q • xt y with hA_def
  set b := I14.contVec P 𝔗 (toTM M 𝔗.k) v s (h - s) with hb
  -- `‖b − A‖² ≤ N_D ε₁²`
  have hA1 : ∀ (δ : Option V × V) (q : Word d s), I4.dartMass P δ q * ‖b q - A q‖ ^ 2 =
      I4.dartMass P δ q * ‖b q - I14.approx P (c δ) q‖ ^ 2 := by
    intro δ q
    unfold I4.dartMass
    split_ifs with hq
    · rw [show A q = I14.approx P (c δ) q from sub_nys_approx_eq P hθ0 c δ q hq]
    · simp
  have hbA : ∑ p, lm P p * ‖b p - A p‖ ^ 2 ≤
      (Real.sqrt (Fintype.card (Option V × V)) * ε₁) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hND0]
    calc ∑ p, lm P p * ‖b p - A p‖ ^ 2
        = ∑ δ, ∑ p, I4.dartMass P δ p * ‖b p - A p‖ ^ 2 := by
          simp only [sub_nys_lm_eq P, Finset.sum_mul]
          exact Finset.sum_comm
      _ = ∑ δ, I14.errSq P 𝔗 (toTM M 𝔗.k) v s (h - s) δ (c δ) := by
          refine Finset.sum_congr rfl fun δ _ => ?_
          simp only [hA1]
          rfl
      _ ≤ ∑ _δ : Option V × V, ε₁ ^ 2 := Finset.sum_le_sum fun δ _ => hcE δ
      _ = (Fintype.card (Option V × V) : ℝ) * ε₁ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  -- `Σ ‖c̃‖² ≤ N_D W`
  have hxt : ∑ y, ‖xt y‖ ^ 2 ≤
      (Fintype.card (Option V × V) : ℝ) * (((Fintype.card V : ℝ) + 2) / ε₁) ^ Cθ := by
    calc ∑ y, ‖xt y‖ ^ 2 = ∑ δ, I14.wNorm θ (c δ) := by
          rw [Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun δ _ => I4.wNorm_eq_vS hθ0 (c δ)
      _ ≤ ∑ _δ : Option V × V, (((Fintype.card V : ℝ) + 2) / ε₁) ^ Cθ :=
          Finset.sum_le_sum fun δ _ => hcW δ
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  -- `‖(1 − UU*)A‖² ≤ β² N_D W`
  have hAb : ∑ p, lm P p * ‖A p - colProjE (lm P) u A p‖ ^ 2 ≤
      (β * Real.sqrt (Fintype.card (Option V × V)) *
        Real.sqrt ((((Fintype.card V : ℝ) + 2) / ε₁) ^ Cθ)) ^ 2 := by
    have e := sub_nys_feat_vec (lm P) u (fun y q => vD P θ y q) (β ^ 2) Hβ xt
    calc ∑ p, lm P p * ‖A p - colProjE (lm P) u A p‖ ^ 2 ≤ β ^ 2 * ∑ y, ‖xt y‖ ^ 2 := e
      _ ≤ β ^ 2 * ((Fintype.card (Option V × V) : ℝ) *
            (((Fintype.card V : ℝ) + 2) / ε₁) ^ Cθ) :=
          mul_le_mul_of_nonneg_left hxt (sq_nonneg β)
      _ = _ := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hND0, Real.sq_sqrt hW0]
          ring
  -- `‖(1 − UU*)Z‖² ≤ (1+ρ')²‖Z‖²`
  have hZb : ∑ p, lm P p * ‖Z p - colProjE (lm P) u Z p‖ ^ 2 ≤
      (1 + ρ') ^ 2 * ∑ p, lm P p * ‖Z p‖ ^ 2 :=
    sub_nys_resid_vec (lm P) u ((1 + ρ') ^ 2) Hρ Z
  have key := sub_nys_bound (lm P) (sub_nys_lm_nonneg P) u b A Z (1 + ρ')
    (Real.sqrt (Fintype.card (Option V × V)) * ε₁)
    (β * Real.sqrt (Fintype.card (Option V × V)) *
      Real.sqrt ((((Fintype.card V : ℝ) + 2) / ε₁) ^ Cθ))
    (by linarith) (by positivity) (by positivity) hbA hAb hZb
  calc _ ≤ _ := key
    _ = _ := by ring

end SubNysWalk

/-- **Node CN-D `sub_nys`** in the node-file convention (design report §12.5.2): `P_sub_nys` is
literally the frozen type. -/
theorem sub_nys : P_sub_nys := @sub_nys_proof

end CritFPTAS.CITN.N
