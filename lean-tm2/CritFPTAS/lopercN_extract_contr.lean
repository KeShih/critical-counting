import CritFPTAS.LOPercLemmas

/-!
# loperc node A15 `extract_contr` (the extracted operators are exact rational contractions)

Frozen statement: `LOPercNodes.lean:221` (`CritFPTAS.LOPerc.extract_contr`, v1, unchanged from v0;
skeleton sha256 `d8536ef4…`); design report `formalization/reports/LOPERC-design.md` §3–§4, §13.
`may_assume` (each taken as an explicit hypothesis whose type is the frozen statement, universally
quantified over its explicit arguments at the same `V`, `d`): A4 `reg_trace_bound`
(`LOPercNodes.lean:94`), A13a `valR_nonneg` (`:261`), A14 `mix_slack` (`:207`), A17a
`zvec_yvec_gram` (`:286`), A17b `facQ_bracket` (`:271`).

Source: learner.md Lemma 9, "*Proof.* `Y^T_{j,i} Y_{j,i} = H̃_j[i,i] ⪯ H°_j[i,i] ⪯ G°_j + εI − ε'I
⪯ (1−τ)(G°_j + εI) − (ε'/2)I ⪯ Ĝ_j − (ε'/2)I`. Hence `M^T M = Ẑ Ĝ^{-1} Y^T Y Ĝ^{-1} Ẑ^T ⪯ (1−κ) Ẑ
Ĝ^{-1} Ẑ^T = (1−κ)P_{ran Ẑ}`."  Here only `MᵀM ⪯ P_{ran Ẑ} ⪯ I` is needed (the frozen statement
is `IsContrQ`, the margin `κ` is not claimed).

## Proof (for `x ∈ ℝ^W`, entry `i` of time `j < t`; time `≥ t` gives `mEnt = 0`)

* `M_i x = Σ_q Y_{(i,q)} c_q` with `w = Ẑ_jᵀx`, `c = Ĝ_j⁻¹ w` (`exc_triple`).
* `‖M_i x‖² = Σ_k (Σ_q F_j[k,(i,q)] c_q)²` (Gram of the images, A17a (ii); `exc_sq_expand`)
  `= Σ_k (Σ_a F_j[k,a] y_a)²` with `y = e_i ⊗ c` (`exc_embed`)
  `≤ yᵀ H°_j y = cᵀ H°_j[i,i] c` (A17b, upper bracket; `H°` QPSD by A14)
  `≤ cᵀ G_j(H°) c + (ε − ε')‖c‖²` (A14, slack in `S_{j,i}`).
* `(1−τ) cᵀ G_j(H°) c ≤ cᵀ Gram(Z_j) c` and `tr Gram(Z_j) ≤ tr G_j(H°)` (`exc_layer`: `j = 0`
  exact, `G_0 = ffᵀ = Gram(Z_0)`; `j = j'+1` by A17b on layer `j'` at `x = V_{j'}ᵀc` and at the
  rows of `V_{j'}`), `tr G_j(H°) ≤ Γ = 9(c(o)² + 1)` (A4 on `H°`, feasible by A14 and A13a), and
  `τΓ ≤ ε'(1 − τ)` (`exc_prm`, `τ = (λε/2)η²/(512B(Γ+1))`), so `cᵀ G_j(H°) c ≤ cᵀ Gram(Z_j) c +
  ε'‖c‖²` (`exc_arith`, with Cauchy–Schwarz `exc_cs`).
* `cᵀ Gram(Z_j) c + ε‖c‖² = cᵀ Ĝ_j c` (A17a (i) at `s = σ` and `s = 0`, `ε = σ²`;
  `exc_gram_shift`) `= ‖Ẑ_j c‖² = ⟨Ẑ_j c, x⟩` (`Ĝ_j c = w`: `Ĝ_j` is positive definite by
  A17a (i), `Ĝ_j ⪰ σ²I`, `σ > 0`, so `invQ_mul`) `≤ ‖x‖²` (`exc_proj`: `0 ≤ ‖Ẑ_j c − x‖²`).

No hypothesis beyond the frozen statement and the five `may_assume` nodes; no source input.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.LOPerc.N

open Matrix
open CritFPTAS.KLA
open scoped RealInnerProductSpace
open CriticalCounting.Ising.Cost

/-! ## 1. Finite-sum algebra (general) -/

/-- **Sum-of-squares expansion** `‖Σ_q c_q Y_q‖² = Σ_{q,q'} c_q c_{q'} ⟨Y_q, Y_{q'}⟩`. -/
theorem exc_sq_expand {R : Type*} [CommSemiring R] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Y : ι → κ → R) (c : ι → R) :
    ∑ α, (∑ q, Y q α * c q) ^ 2 = ∑ q, ∑ q', c q * c q' * ∑ α, Y q α * Y q' α := by
  calc ∑ α, (∑ q, Y q α * c q) ^ 2 = ∑ α, ∑ q, ∑ q', (Y q α * c q) * (Y q' α * c q') := by
        simp only [sq, Finset.sum_mul_sum]
    _ = ∑ q, ∑ α, ∑ q', (Y q α * c q) * (Y q' α * c q') := Finset.sum_comm
    _ = ∑ q, ∑ q', ∑ α, (Y q α * c q) * (Y q' α * c q') :=
        Finset.sum_congr rfl fun q _ => Finset.sum_comm
    _ = _ := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ =>
          Finset.sum_congr rfl fun α _ => by ring

/-- The quadratic form as a double sum. -/
theorem exc_quad {R : Type*} [CommSemiring R] {ι : Type*} [Fintype ι] (A : Matrix ι ι R)
    (x : ι → R) : x ⬝ᵥ (A *ᵥ x) = ∑ q, ∑ q', x q * x q' * A q q' := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => by ring

/-- **The triple product** `Σ_b (Σ_q Y_q Σ_{q'} G_{qq'} Z_{q'b}) x_b = Σ_q Y_q Σ_{q'} G_{qq'} (Z x)_{q'}`. -/
theorem exc_triple {R : Type*} [CommSemiring R] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Y : ι → R) (G : ι → ι → R) (Z : ι → κ → R) (x : κ → R) :
    ∑ b, (∑ q, Y q * ∑ q', G q q' * Z q' b) * x b =
      ∑ q, Y q * ∑ q', G q q' * ∑ b, Z q' b * x b := by
  calc ∑ b, (∑ q, Y q * ∑ q', G q q' * Z q' b) * x b
        = ∑ b, ∑ q, ∑ q', Y q * (G q q' * Z q' b) * x b := by
          simp only [Finset.sum_mul, Finset.mul_sum]
    _ = ∑ q, ∑ b, ∑ q', Y q * (G q q' * Z q' b) * x b := Finset.sum_comm
    _ = ∑ q, ∑ q', ∑ b, Y q * (G q q' * Z q' b) * x b :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => by ring

/-- **The embedded vector** `y = Σ_q c_q δ_{e(q)}`: `Σ_a g_a y_a = Σ_q g_{e(q)} c_q`. -/
theorem exc_embed {R : Type*} [CommSemiring R] {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (e : ι → κ) (c : ι → R) (y : κ → R)
    (hy : ∀ a, y a = ∑ q, if a = e q then c q else 0) (g : κ → R) :
    ∑ a, g a * y a = ∑ q, g (e q) * c q := by
  simp only [hy, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **The Gram shift** `Gram(Z) = Gram(Z₀) + s I` on quadratic forms. -/
theorem exc_gram_shift {R : Type*} [CommRing R] {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] (Z Z0 : ι → κ → R) (s : R)
    (hrel : ∀ q q', ∑ α, Z q α * Z q' α = ∑ α, Z0 q α * Z0 q' α + (if q = q' then s else 0))
    (c : ι → R) :
    ∑ α, (∑ q, Z q α * c q) ^ 2 = ∑ α, (∑ q, Z0 q α * c q) ^ 2 + s * (c ⬝ᵥ c) := by
  rw [exc_sq_expand, exc_sq_expand]
  simp only [hrel, mul_add, Finset.sum_add_distrib]
  congr 1
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, dotProduct,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ => by ring

/-- **Cauchy–Schwarz** `‖Σ_q c_q Z_q‖² ≤ ‖c‖² Σ_q ‖Z_q‖²`. -/
theorem exc_cs {ι κ : Type*} [Fintype ι] [Fintype κ] (Z : ι → κ → ℝ) (c : ι → ℝ) :
    ∑ α, (∑ q, Z q α * c q) ^ 2 ≤ (c ⬝ᵥ c) * ∑ q, ∑ α, Z q α ^ 2 := by
  calc ∑ α, (∑ q, Z q α * c q) ^ 2 ≤ ∑ α, (∑ q, Z q α ^ 2) * ∑ q, c q ^ 2 :=
        Finset.sum_le_sum fun α _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = (∑ q, c q ^ 2) * ∑ q, ∑ α, Z q α ^ 2 := by
        rw [← Finset.sum_mul, mul_comm, Finset.sum_comm]
    _ = (c ⬝ᵥ c) * ∑ q, ∑ α, Z q α ^ 2 := by simp only [dotProduct, sq]

/-- **Projection** `‖u‖² = ⟨u, x⟩ ⇒ ‖u‖² ≤ ‖x‖²` (from `0 ≤ ‖u − x‖²`). -/
theorem exc_proj {ι : Type*} [Fintype ι] (u x : ι → ℝ) (h : ∑ β, u β ^ 2 = ∑ β, u β * x β) :
    ∑ β, u β ^ 2 ≤ ∑ β, x β ^ 2 := by
  have h0 : 0 ≤ ∑ β, (u β - x β) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have e : ∀ β, (u β - x β) ^ 2 = u β ^ 2 - 2 * (u β * x β) + x β ^ 2 := fun β => by ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at h0
  linarith

/-- **`IsContrQ` from the coordinate form** `Σ_a (Σ_b A_{ab} y_b)² ≤ Σ_b y_b²` (as in
`ContrCert.isContrQ`). -/
theorem exc_isContrQ_of {r : ℕ} (A : Matrix (Fin r) (Fin r) ℚ)
    (h : ∀ y : Fin r → ℝ, ∑ a, (∑ b, (A a b : ℝ) * y b) ^ 2 ≤ ∑ b, y b ^ 2) : IsContrQ A := by
  intro x
  have hx : (ratOp A x).ofLp = (A.map (fun q : ℚ => (q : ℝ))) *ᵥ x.ofLp := rfl
  have key : ‖ratOp A x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, hx]
    simpa [mulVec, dotProduct] using h x.ofLp
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 key

/-- **The final arithmetic** of learner.md Lemma 9 (the chain `MᵀM ⪯ Ẑ Ĝ⁻¹ Ẑᵀ ⪯ I` on one
vector). -/
theorem exc_arith {Lhs A1 bq gq cc Q trZ Γ U X ε ε' τ : ℝ} (h1 : Lhs = A1) (h2 : A1 ≤ bq)
    (h3 : ε' * cc ≤ gq + ε * cc - bq) (h4 : (1 - τ) * gq ≤ Q) (h5 : Q ≤ cc * trZ)
    (h6 : trZ ≤ Γ) (h7 : τ * Γ ≤ ε' * (1 - τ)) (h8 : U = Q + ε * cc) (h9 : U ≤ X)
    (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hcc : 0 ≤ cc) : Lhs ≤ X := by
  have hQ : Q ≤ cc * Γ := h5.trans (mul_le_mul_of_nonneg_left h6 hcc)
  have ha : τ * Q ≤ τ * (cc * Γ) := mul_le_mul_of_nonneg_left hQ hτ0
  have hb : cc * (τ * Γ) ≤ cc * (ε' * (1 - τ)) := mul_le_mul_of_nonneg_left h7 hcc
  have hc : (1 - τ) * gq ≤ (1 - τ) * (Q + ε' * cc) := by nlinarith
  have hg : gq ≤ Q + ε' * cc := le_of_mul_le_mul_left hc (by linarith)
  linarith

section Obj

variable {V : Type} [DecidableEq V] {d : ℕ}

/-! ## 2. Parameters -/

/-- The endpoint scale bounds the upper square-root bracket of `‖f‖²` (as `valB_sqrtHi_f_le` of
the parallel A5 file, which this file cannot import). -/
theorem exc_sqrtHi_f_le (o : ObjRepT V d) :
    sqrtHi (∑ p, o.f p * o.f p) 1 ≤ ((cO o : ℕ) : ℚ) := by
  unfold cO
  refine le_trans ?_ (Nat.le_ceil _)
  unfold maxQ
  split_ifs with h1 h2 <;> linarith

/-- `‖g‖² ≤ n²` from `sqrtHi(‖g‖², 1) ≤ n` (as `valB_sum_sq_le`). -/
theorem exc_sum_sq_le {r : ℕ} (g : Fin r → ℚ) (n : ℕ)
    (h : sqrtHi (∑ p, g p * g p) 1 ≤ (n : ℚ)) : ∑ p, ((g p : ℚ) : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
  have hx : 0 ≤ ∑ p, g p * g p := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  obtain ⟨h0, -, -, hd⟩ := sqrt_bracket hx one_pos
  have hpos : 0 ≤ sqrtHi (∑ p, g p * g p) 1 := by linarith
  have hsq := (sqrt_bracket_sq hx one_pos).2
  have hq : ∑ p, g p * g p ≤ (n : ℚ) ^ 2 := hsq.trans (pow_le_pow_left₀ hpos h 2)
  have hR : ((∑ p, g p * g p : ℚ) : ℝ) ≤ (((n : ℚ) ^ 2 : ℚ) : ℝ) := by exact_mod_cast hq
  push_cast at hR
  simpa [sq] using hR

/-- **The parameter arithmetic of Lemma 9** on abstract rationals (no unfolding of `prmOf`): with
`σ = η/(24c(t+1)(r+1))`, `ε = σ²`, `B = 18c⁴`, `λ = η²/(64B)`, `τ = (λε/2)η²/(512B(Γ+1))`,
`Γ = 9(c² + 1)`. -/
theorem exc_prm_core {η c tq rq σ ε B lam τ : ℚ} (hη0 : 0 < η) (hη1 : η ≤ 1) (hc1 : 1 ≤ c)
    (ht : 0 ≤ tq) (hr : 0 ≤ rq) (hσ : σ = η / (24 * c * (tq + 1) * (rq + 1)))
    (hε : ε = σ * σ) (hB : B = 18 * (c * c * (c * c))) (hlam : lam = η * η / (64 * B))
    (hτ : τ = lam * ε / 2 * (η * η) / (512 * B * (9 * (c * c + 1) + 1))) :
    0 < lam * ε / 2 ∧ 0 < τ ∧ τ ≤ 1 / 2 ∧ τ * (9 * (c ^ 2 + 1)) ≤ lam * ε / 2 * (1 - τ) ∧
      tq * ε * rq ≤ 1 ∧ 0 < σ := by
  have hD1 : (24 : ℚ) ≤ 24 * c * (tq + 1) * (rq + 1) := by
    have h1 : (1 : ℚ) ≤ c * (tq + 1) := by nlinarith
    have h2 : (1 : ℚ) ≤ c * (tq + 1) * (rq + 1) := by nlinarith
    nlinarith
  have htr : tq * rq ≤ 24 * c * (tq + 1) * (rq + 1) := by
    have h1 : tq * rq ≤ (tq + 1) * (rq + 1) := by nlinarith
    have h0 : (0 : ℚ) ≤ (tq + 1) * (rq + 1) := by positivity
    have h2 : (tq + 1) * (rq + 1) ≤ 24 * c * (tq + 1) * (rq + 1) := by nlinarith
    linarith
  obtain ⟨D, hD⟩ : ∃ D, D = 24 * c * (tq + 1) * (rq + 1) := ⟨_, rfl⟩
  rw [← hD] at hσ hD1 htr
  have hDpos : 0 < D := by linarith
  have hD0 : D ≠ 0 := hDpos.ne'
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  have hσ1 : σ ≤ 1 := by rw [hσ, div_le_one hDpos]; linarith
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hε1 : ε ≤ 1 := by rw [hε]; nlinarith
  have hcc : 1 ≤ c * c := by nlinarith
  have hc4 : 1 ≤ c * c * (c * c) := by nlinarith
  have hB18 : 18 ≤ B := by rw [hB]; linarith
  have hBpos : 0 < B := by linarith
  have hB0 : B ≠ 0 := hBpos.ne'
  have hηη : η * η ≤ 1 := by nlinarith
  have hlam0 : 0 < lam := by rw [hlam]; positivity
  have hlam1 : lam ≤ 1 := by
    rw [hlam, div_le_one (by positivity)]
    linarith
  obtain ⟨ε', hε'⟩ : ∃ ε', ε' = lam * ε / 2 := ⟨_, rfl⟩
  rw [← hε'] at hτ ⊢
  have hε'0 : 0 < ε' := by rw [hε']; positivity
  have hε'1 : ε' ≤ 1 / 2 := by
    have : lam * ε ≤ 1 := by nlinarith
    rw [hε']; linarith
  obtain ⟨Γ, hΓ⟩ : ∃ Γ, Γ = 9 * (c * c + 1) := ⟨_, rfl⟩
  rw [← hΓ] at hτ
  have hΓ0 : 0 < Γ := by rw [hΓ]; positivity
  have hΓ1 : Γ + 1 ≠ 0 := by linarith
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  have hτG : τ * (Γ + 1) = ε' * (η * η) / (512 * B) := by
    rw [hτ]
    field_simp
  have hkey : ε' * (η * η) / (512 * B) ≤ ε' / 9216 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 : ε' * (η * η) ≤ ε' * 1 := mul_le_mul_of_nonneg_left hηη hε'0.le
    have h2 : ε' * (512 * 18) ≤ ε' * (512 * B) :=
      mul_le_mul_of_nonneg_left (by linarith) hε'0.le
    nlinarith
  have hτΓ0 : 0 < τ * Γ := mul_pos hτ0 hΓ0
  have hτΓ1 : τ * Γ ≤ ε' / 9216 := by linarith
  have hτ12 : τ ≤ 1 / 2 := by linarith
  refine ⟨hε'0, hτ0, hτ12, ?_, ?_, hσ0⟩
  · have e9 : 9 * (c ^ 2 + 1) = Γ := by rw [hΓ]; ring
    rw [e9]
    have h3 : ε' * τ ≤ ε' * (1 / 2) := mul_le_mul_of_nonneg_left hτ12 hε'0.le
    linarith
  · have key : tq * ε * rq = (tq * rq) * (η * η) / (D * D) := by
      rw [hε, hσ]
      field_simp
    rw [key, div_le_one (by positivity)]
    have htr0 : 0 ≤ tq * rq := mul_nonneg ht hr
    calc tq * rq * (η * η) ≤ D * 1 := mul_le_mul htr hηη (by positivity) hDpos.le
      _ ≤ D * D := by nlinarith

/-- **The parameter facts of Lemma 9** at `prmOf o t η₀`: the slack `ε' = λε/2 > 0`, the bracket
tolerance `0 < τ ≤ 1/2`, the choice of `τ` ("Choose `τ` with `τ(Γ + ε) ≤ ε'/2`"; here
`τΓ ≤ ε'(1 − τ)` with `Γ = 9(c² + 1)`), the noise term `tεr ≤ 1`, and `σ > 0`. -/
theorem exc_prm (o : ObjRepT V d) (t : ℕ) {η₀ : ℚ} (hη : 0 < η₀) :
    0 < (prmOf o t η₀).lam * (prmOf o t η₀).ε / 2 ∧ 0 < (prmOf o t η₀).τ ∧
      (prmOf o t η₀).τ ≤ 1 / 2 ∧
      (prmOf o t η₀).τ * (9 * (((cO o : ℕ) : ℚ) ^ 2 + 1)) ≤
        (prmOf o t η₀).lam * (prmOf o t η₀).ε / 2 * (1 - (prmOf o t η₀).τ) ∧
      (t : ℚ) * (prmOf o t η₀).ε * (o.r : ℚ) ≤ 1 ∧ 0 < (prmOf o t η₀).σ :=
  exc_prm_core (η := (prmOf o t η₀).η) (c := ((cO o : ℕ) : ℚ)) (tq := (t : ℚ))
    (rq := (o.r : ℚ)) (σ := (prmOf o t η₀).σ) (ε := (prmOf o t η₀).ε) (B := (prmOf o t η₀).B)
    (lam := (prmOf o t η₀).lam) (τ := (prmOf o t η₀).τ) (prm_eta o t hη).1 (prm_eta o t hη).2.2
    (by exact_mod_cast one_le_cO o) (Nat.cast_nonneg t) (Nat.cast_nonneg o.r) rfl rfl rfl rfl rfl

/-! ## 3. One layer: `G_j(H)` against the Gram matrix of the aggregates `Z_j` -/

/-- **The layer comparison** (learner.md Lemma 9: "`(1−τ)H°_j ⪯ H̃_j ⪯ H°_j`" transported through
`Z_{j+1} = F_j V_jᵀ`): for factors `F` with the brackets `hfac` against a real point `H`, and the
aggregate Gram identity `hgram` (A17a (i) at `s = 0`), `(1−τ) cᵀG_j(H)c ≤ ‖Z_j c‖²` and
`Σ_q ‖Z_j(q)‖² ≤ tr G_j(H)`.  Layer `0` is exact (`Z_0 = f ⊗ u`, `G_0 = ffᵀ`). -/
theorem exc_layer (o : ObjRepT V d) (t : ℕ) (F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ)
    (H : PtR o t) {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hfac : ∀ (j : Fin t) (x : Fin (nH o) → ℝ),
      (1 - τ) * (x ⬝ᵥ (H j *ᵥ x)) ≤ ∑ k, (∑ a, (F j k a : ℝ) * x a) ^ 2 ∧
      ∑ k, (∑ a, (F j k a : ℝ) * x a) ^ 2 ≤ x ⬝ᵥ (H j *ᵥ x))
    (hgram : ∀ (j : Fin (t + 1)) (q q' : Fin o.r),
      ∑ α, zvec o t 0 F j q α * zvec o t 0 F j q' α =
        (∑ k, zcoord o t F j k q * zcoord o t F j k q') + (if q = q' then (0 : ℚ) * 0 else 0) +
          (if (j : ℕ) = 0 then o.f q * o.f q' else 0))
    (jt : Fin t) (c : Fin o.r → ℝ) :
    (1 - τ) * (c ⬝ᵥ (gR o t H jt *ᵥ c)) ≤
        ∑ α, (∑ q, (zvec o t 0 F (Fin.castSucc jt) q α : ℝ) * c q) ^ 2 ∧
      ∑ q, ∑ α, (zvec o t 0 F (Fin.castSucc jt) q α : ℝ) ^ 2 ≤ (gR o t H jt).trace := by
  rcases jt with ⟨_ | j', hj⟩
  · -- layer `0`
    have hc0 : (Fin.castSucc (⟨0, hj⟩ : Fin t) : Fin (t + 1)) = 0 := Fin.ext (by simp)
    have hg0 : gR o t H ((⟨0, hj⟩ : Fin t) : ℕ) =
        Matrix.of fun p p' => ((o.f p : ℚ) : ℝ) * ((o.f p' : ℚ) : ℝ) := rfl
    rw [hc0, hg0]
    have hG : ∀ q q', ∑ α, (zvec o t 0 F 0 q α : ℝ) * (zvec o t 0 F 0 q' α : ℝ) =
        ((o.f q : ℚ) : ℝ) * ((o.f q' : ℚ) : ℝ) := by
      intro q q'
      have h := hgram 0 q q'
      simp [zcoord] at h
      exact_mod_cast h
    have hQ : ∑ α, (∑ q, (zvec o t 0 F 0 q α : ℝ) * c q) ^ 2 =
        c ⬝ᵥ ((Matrix.of fun p p' => ((o.f p : ℚ) : ℝ) * ((o.f p' : ℚ) : ℝ)) *ᵥ c) := by
      rw [exc_sq_expand, exc_quad]
      simp only [hG, Matrix.of_apply]
    have hQ0 : 0 ≤ ∑ α, (∑ q, (zvec o t 0 F 0 q α : ℝ) * c q) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    refine ⟨?_, ?_⟩
    · rw [← hQ]
      have := mul_nonneg hτ0 hQ0
      linarith
    · simp only [Matrix.trace, Matrix.diag, Matrix.of_apply]
      refine le_of_eq (Finset.sum_congr rfl fun q _ => ?_)
      simp only [sq]
      exact hG q q
  · -- layer `j' + 1`
    have hjt' : j' < t := by omega
    have hcs : (Fin.castSucc (⟨j' + 1, hj⟩ : Fin t) : Fin (t + 1)) = (⟨j', hjt'⟩ : Fin t).succ :=
      Fin.ext rfl
    rw [hcs]
    have hzc : ∀ k q, zcoord o t F (⟨j', hjt'⟩ : Fin t).succ k q =
        ∑ a, F ⟨j', hjt'⟩ k a * vmat o j' q a := fun k q => rfl
    have hG : ∀ q q', ∑ α, (zvec o t 0 F (⟨j', hjt'⟩ : Fin t).succ q α : ℝ) *
          (zvec o t 0 F (⟨j', hjt'⟩ : Fin t).succ q' α : ℝ) =
        ∑ k, (∑ a, (F ⟨j', hjt'⟩ k a : ℝ) * vmatR o j' q a) *
          (∑ a, (F ⟨j', hjt'⟩ k a : ℝ) * vmatR o j' q' a) := by
      intro q q'
      have h := hgram (⟨j', hjt'⟩ : Fin t).succ q q'
      have hne : ¬ (((⟨j', hjt'⟩ : Fin t).succ : Fin (t + 1)) : ℕ) = 0 := Nat.succ_ne_zero j'
      rw [if_neg hne] at h
      simp only [hzc, mul_zero, ite_self, add_zero] at h
      have h' := congrArg (fun r : ℚ => (r : ℝ)) h
      push_cast at h'
      simpa [vmatR] using h'
    have hgR1 : gR o t H ((⟨j' + 1, hj⟩ : Fin t) : ℕ) =
        Matrix.of fun p p' => ∑ a, vmatR o j' p a * ∑ b, H ⟨j', hjt'⟩ a b * vmatR o j' p' b := by
      show (if h : j' < t then _ else 0) = _
      exact dif_pos hjt'
    have hgR : gR o t H ((⟨j' + 1, hj⟩ : Fin t) : ℕ) =
        vmatR o j' * H ⟨j', hjt'⟩ * (vmatR o j')ᵀ := by
      rw [hgR1]
      ext p p'
      simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum,
        Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    refine ⟨?_, ?_⟩
    · -- `x = V_{j'}ᵀ c`
      set v : Fin (nH o) → ℝ := (vmatR o j')ᵀ *ᵥ c with hv
      have hqf : c ⬝ᵥ ((vmatR o j' * H ⟨j', hjt'⟩ * (vmatR o j')ᵀ) *ᵥ c) =
          v ⬝ᵥ (H ⟨j', hjt'⟩ *ᵥ v) := by
        rw [hv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          ← Matrix.mulVec_transpose]
      have hin : ∀ k, ∑ q, (∑ a, (F ⟨j', hjt'⟩ k a : ℝ) * vmatR o j' q a) * c q =
          ∑ a, (F ⟨j', hjt'⟩ k a : ℝ) * v a := by
        intro k
        simp only [hv, mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun q _ => by ring
      have hQ : ∑ α, (∑ q, (zvec o t 0 F (⟨j', hjt'⟩ : Fin t).succ q α : ℝ) * c q) ^ 2 =
          ∑ k, (∑ a, (F ⟨j', hjt'⟩ k a : ℝ) * v a) ^ 2 := by
        simp only [← hin]
        rw [exc_sq_expand, exc_sq_expand]
        simp only [hG]
      rw [hgR, hqf, hQ]
      exact (hfac ⟨j', hjt'⟩ v).1
    · rw [hgR1]
      simp only [Matrix.trace, Matrix.diag, Matrix.of_apply]
      refine Finset.sum_le_sum fun q _ => ?_
      have h1 : ∑ α, (zvec o t 0 F (⟨j', hjt'⟩ : Fin t).succ q α : ℝ) ^ 2 =
          ∑ k, (∑ a, (F ⟨j', hjt'⟩ k a : ℝ) * vmatR o j' q a) ^ 2 := by
        simp only [sq]
        exact hG q q
      rw [h1]
      exact (hfac ⟨j', hjt'⟩ (fun a => vmatR o j' q a)).2

/-! ## 4. The node -/

/-- **[PROVED] A15** (the implication `A4 ∧ A13a ∧ A14 ∧ A17a ∧ A17b ⇒ A15`; statement verbatim
from `LOPercNodes.lean:221`, each hypothesis `H_<node>` verbatim from the frozen statement of
`<node>`). -/
theorem extract_contr_proof
    (H_reg_trace_bound : ∀ (o : ObjRepT V d) (hnd : (o.ent.map Prod.fst).Nodup) (t : ℕ)
      (hccp : o.LayerCCP t) {ε θ' : ℝ} (hε : 0 ≤ ε) (H : PtR o t) (hF : RegFeas o t ε θ' H)
      (j : ℕ) (hj : j ≤ t),
      (gR o t H j).trace ≤
        (1 + 1 / ((t : ℝ) + 1)) ^ (2 * j) * (∑ p, ((o.f p : ℚ) : ℝ) ^ 2 + j * ε * o.r))
    (H_valR_nonneg : ∀ (o : ObjRepT V d) (t : ℕ) (H : PtR o t) (hH : ∀ j, QPSD (H j)),
      0 ≤ valR o t H)
    (H_mix_slack : ∀ (o : ObjRepT V d) (t : ℕ) {η₀ : ℚ} (hη : 0 < η₀) (Hf : Pt o t)
      (hF : RegFeas o t (prmOf o t η₀).ε 0 (ptR Hf)),
      (∀ j x, ((prmOf o t η₀).lam * (prmOf o t η₀).ε / 2 : ℚ) * (x ⬝ᵥ x) ≤
          x ⬝ᵥ (ptR (hoPt o t (prmOf o t η₀) Hf) j *ᵥ x)) ∧
        (∀ j i x, ((prmOf o t η₀).lam * (prmOf o t η₀).ε / 2 : ℚ) * (x ⬝ᵥ x) ≤
          x ⬝ᵥ (sR o t (prmOf o t η₀).ε (ptR (hoPt o t (prmOf o t η₀) Hf)) j i *ᵥ x)) ∧
        (1 - ((prmOf o t η₀).lam : ℝ)) * valR o t (ptR Hf) ≤
          valR o t (ptR (hoPt o t (prmOf o t η₀) Hf)))
    (H_zvec_yvec_gram : ∀ (o : ObjRepT V d) (t : ℕ) (s : ℚ)
      (F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ),
      (∀ (j j' : Fin (t + 1)) (q q' : Fin o.r),
        ∑ α, zvec o t s F j q α * zvec o t s F j' q' α =
          if j = j' then
            (∑ k, zcoord o t F j k q * zcoord o t F j k q') + (if q = q' then s * s else 0) +
              (if (j : ℕ) = 0 then o.f q * o.f q' else 0)
          else 0) ∧
      (∀ (j j' : Fin t) (a b : Fin (nH o)),
        ∑ α, yvec o t F j a α * yvec o t F j' b α =
          if j = j' then ∑ k, F j k a * F j k b else 0) ∧
      (∀ (j : Fin t) (a : Fin (nH o)) (j' : Fin (t + 1)) (q : Fin o.r),
        ∑ α, yvec o t F j a α * zvec o t s F j' q α =
          if (j : ℕ) + 1 = j' then ∑ k, F j k a * zcoord o t F j' k q else 0) ∧
      (∀ q : Fin o.r, zvec o t 0 F 0 q = fun α => o.f q * uvec o t α) ∧
      (∀ (j : Fin t) (p : Fin o.r),
        zvec o t 0 F j.succ p = fun α => ∑ a, vmat o j p a * yvec o t F j a α))
    (H_facQ_bracket : ∀ {n : ℕ} {τ : ℚ} (hτ : 0 < τ) (hτ1 : τ ≤ 1)
      (H : Matrix (Fin n) (Fin n) ℚ) (hH : QPSD (H.map (fun q : ℚ => (q : ℝ)))) (x : Fin n → ℝ),
      (1 - (τ : ℝ)) * (x ⬝ᵥ (H.map (fun q : ℚ => (q : ℝ)) *ᵥ x)) ≤
          ∑ k, (∑ a, (facQ τ H k a : ℝ) * x a) ^ 2 ∧
        ∑ k, (∑ a, (facQ τ H k a : ℝ) * x a) ^ 2 ≤ x ⬝ᵥ (H.map (fun q : ℚ => (q : ℝ)) *ᵥ x))
    (o : ObjRepT V d) (hnd : (o.ent.map Prod.fst).Nodup) (t : ℕ)
    (hccp : o.LayerCCP t) {η₀ : ℚ} (hη : 0 < η₀) (Hf : Pt o t)
    (hF : RegFeas o t (prmOf o t η₀).ε 0 (ptR Hf)) (i : Fin o.ent.length) :
    IsContrQ (mEnt o t (prmOf o t η₀).σ (facs o t (prmOf o t η₀) Hf) i) := by
  -- parameters
  obtain ⟨hε'0, hτ0, hτ12, hτΓ, hter, hσ0⟩ := exc_prm o t hη
  have hf2 := exc_sum_sq_le o.f (cO o) (exc_sqrtHi_f_le o)
  set P := prmOf o t η₀ with hP
  set F := facs o t P Hf with hFdef
  set Ho := hoPt o t P Hf with hHo
  -- an entry of time `≥ t` is extracted as `0`
  by_cases hjt : (o.ent.get i).1.1 < t
  swap
  · have h0 : mEnt o t P.σ F i = 0 := by unfold mEnt; exact dif_neg hjt
    rw [h0]
    exact isContrQ_zero
  set jt : Fin t := ⟨(o.ent.get i).1.1, hjt⟩ with hjtdef
  have hM0 : mEnt o t P.σ F i = Matrix.of fun α β =>
      ∑ q, yvec o t F jt (finProdFinEquiv (i, q)) α *
        ∑ q', invQ o.r (ghat o t P.σ F (Fin.castSucc jt)) q q' *
          zvec o t P.σ F (Fin.castSucc jt) q' β := by
    unfold mEnt
    exact dif_pos hjt
  have hM : ∀ α β, mEnt o t P.σ F i α β = ∑ q, yvec o t F jt (finProdFinEquiv (i, q)) α *
      ∑ q', invQ o.r (ghat o t P.σ F (Fin.castSucc jt)) q q' *
        zvec o t P.σ F (Fin.castSucc jt) q' β := fun α β => by rw [hM0]; rfl
  -- real parameters
  have hεR : (0 : ℝ) ≤ (P.ε : ℝ) := by
    have : (0 : ℚ) ≤ P.ε := mul_self_nonneg P.σ
    exact_mod_cast this
  have hε'R : (0 : ℝ) ≤ ((P.lam * P.ε / 2 : ℚ) : ℝ) := by exact_mod_cast hε'0.le
  have hτR0 : (0 : ℝ) ≤ (P.τ : ℝ) := by exact_mod_cast hτ0.le
  have hτq1' : P.τ < 1 := lt_of_le_of_lt hτ12 (by norm_num)
  have hτR1 : (P.τ : ℝ) < 1 := by exact_mod_cast hτq1'
  have hτq1 : P.τ ≤ 1 := hτq1'.le
  -- A14: the mixed point is QPSD with slack, hence feasible (with A13a)
  obtain ⟨hs1, hs2, -⟩ := H_mix_slack o t hη Hf hF
  have hdot0 : ∀ {n : ℕ} (x : Fin n → ℝ), 0 ≤ x ⬝ᵥ x := fun x =>
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hpsd : ∀ j, QPSD (ptR Ho j) := fun j x => le_trans (mul_nonneg hε'R (hdot0 x)) (hs1 j x)
  have hfeas : RegFeas o t P.ε 0 (ptR Ho) :=
    ⟨hpsd, fun j i x => le_trans (mul_nonneg hε'R (hdot0 x)) (hs2 j i x),
      H_valR_nonneg o t (ptR Ho) hpsd⟩
  -- A17b on every layer of `H°`
  have hfac : ∀ (j : Fin t) (x : Fin (nH o) → ℝ),
      (1 - (P.τ : ℝ)) * (x ⬝ᵥ (ptR Ho j *ᵥ x)) ≤ ∑ k, (∑ a, (F j k a : ℝ) * x a) ^ 2 ∧
      ∑ k, (∑ a, (F j k a : ℝ) * x a) ^ 2 ≤ x ⬝ᵥ (ptR Ho j *ᵥ x) :=
    fun j x => H_facQ_bracket hτ0 hτq1 (Ho j) (hpsd j) x
  -- A17a (i) at `s = 0` (Gram of `Z_j`) and the shift `Ĝ_j = Gram(Z_j) + σ²I`
  have hgram0 : ∀ (j : Fin (t + 1)) (q q' : Fin o.r),
      ∑ α, zvec o t 0 F j q α * zvec o t 0 F j q' α =
        (∑ k, zcoord o t F j k q * zcoord o t F j k q') + (if q = q' then (0 : ℚ) * 0 else 0) +
          (if (j : ℕ) = 0 then o.f q * o.f q' else 0) := by
    intro j q q'
    rw [(H_zvec_yvec_gram o t 0 F).1 j j q q', if_pos rfl]
  have hrelQ : ∀ q q', ∑ α, zvec o t P.σ F (Fin.castSucc jt) q α *
        zvec o t P.σ F (Fin.castSucc jt) q' α =
      ∑ α, zvec o t 0 F (Fin.castSucc jt) q α * zvec o t 0 F (Fin.castSucc jt) q' α +
        (if q = q' then P.σ * P.σ else 0) := by
    intro q q'
    rw [(H_zvec_yvec_gram o t P.σ F).1 _ _ q q', hgram0, if_pos rfl]
    split_ifs <;> ring
  have hrelR : ∀ q q', ∑ α, (zvec o t P.σ F (Fin.castSucc jt) q α : ℝ) *
        (zvec o t P.σ F (Fin.castSucc jt) q' α : ℝ) =
      ∑ α, (zvec o t 0 F (Fin.castSucc jt) q α : ℝ) * (zvec o t 0 F (Fin.castSucc jt) q' α : ℝ) +
        (if q = q' then (P.ε : ℝ) else 0) := by
    intro q q'
    have h := hrelQ q q'
    have hεσ : (P.ε : ℝ) = ((P.σ * P.σ : ℚ) : ℝ) := rfl
    rw [hεσ]
    split_ifs at h ⊢ <;> exact_mod_cast h
  -- `Ĝ_j` is positive definite (`⪰ σ²I`), so `invQ` inverts it
  have hpd : ∀ v : Fin o.r → ℚ, v ≠ 0 → 0 < v ⬝ᵥ (ghat o t P.σ F (Fin.castSucc jt) *ᵥ v) := by
    intro v hv
    have e1 : v ⬝ᵥ (ghat o t P.σ F (Fin.castSucc jt) *ᵥ v) =
        ∑ α, (∑ q, zvec o t P.σ F (Fin.castSucc jt) q α * v q) ^ 2 := by
      rw [exc_quad, exc_sq_expand]
      rfl
    rw [e1, exc_gram_shift _ _ _ hrelQ v]
    have hvv : 0 < v ⬝ᵥ v := by
      have h0 : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
      have hne : v ⬝ᵥ v ≠ 0 := fun h => hv (dotProduct_self_eq_zero.1 h)
      exact lt_of_le_of_ne h0 (Ne.symm hne)
    have hσσ : 0 < P.σ * P.σ := mul_pos hσ0 hσ0
    have hS : 0 ≤ ∑ α, (∑ q, zvec o t 0 F (Fin.castSucc jt) q α * v q) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact add_pos_of_nonneg_of_pos hS (mul_pos hσσ hvv)
  have hmulR : (ghat o t P.σ F (Fin.castSucc jt)).map (fun q : ℚ => (q : ℝ)) *
      (invQ o.r (ghat o t P.σ F (Fin.castSucc jt))).map (fun q : ℚ => (q : ℝ)) = 1 := by
    have h := congrArg (Rat.castHom ℝ).mapMatrix (invQ_mul _ hpd)
    rw [map_mul, map_one] at h
    exact h
  -- A4: `tr G_j(H°) ≤ Γ = 9(c² + 1)`
  have hθ1 : (1 : ℝ) ≤ 1 + 1 / ((t : ℝ) + 1) := by
    have : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
    linarith
  have hθ : (1 + 1 / ((t : ℝ) + 1)) ^ (2 * (o.ent.get i).1.1) ≤ 9 := by
    calc (1 + 1 / ((t : ℝ) + 1)) ^ (2 * (o.ent.get i).1.1)
        ≤ (1 + 1 / ((t : ℝ) + 1)) ^ (2 * t) := pow_le_pow_right₀ hθ1 (by omega)
      _ = ((1 + 1 / ((t : ℝ) + 1)) ^ t) ^ 2 := by rw [pow_mul']
      _ ≤ 3 ^ 2 := pow_le_pow_left₀ (by positivity) (theta_pow_le_three t) 2
      _ = 9 := by norm_num
  have hΓ : (gR o t (ptR Ho) jt).trace ≤ 9 * (((cO o : ℕ) : ℝ) ^ 2 + 1) := by
    have hT := H_reg_trace_bound o hnd t hccp hεR (ptR Ho) hfeas (o.ent.get i).1.1 hjt.le
    have hj0 : ((o.ent.get i).1.1 : ℝ) * (P.ε : ℝ) * (o.r : ℝ) ≤ 1 := by
      have h2 : (t : ℝ) * (P.ε : ℝ) * (o.r : ℝ) ≤ 1 := by exact_mod_cast hter
      have h3 : ((o.ent.get i).1.1 : ℝ) ≤ t := by exact_mod_cast hjt.le
      exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hεR)
        (Nat.cast_nonneg _)) h2
    have hs0 : 0 ≤ ∑ p, ((o.f p : ℚ) : ℝ) ^ 2 + ((o.ent.get i).1.1 : ℝ) * (P.ε : ℝ) * (o.r : ℝ) :=
      add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hεR) (Nat.cast_nonneg _))
    calc (gR o t (ptR Ho) jt).trace ≤ _ := hT
      _ ≤ 9 * (((cO o : ℕ) : ℝ) ^ 2 + 1) := mul_le_mul hθ (add_le_add hf2 hj0) hs0 (by norm_num)
  have h7 : (P.τ : ℝ) * (9 * (((cO o : ℕ) : ℝ) ^ 2 + 1)) ≤
      ((P.lam * P.ε / 2 : ℚ) : ℝ) * (1 - (P.τ : ℝ)) := by exact_mod_cast hτΓ
  -- the vector computation
  apply exc_isContrQ_of
  intro x
  set w : Fin o.r → ℝ := fun q => ∑ β, (zvec o t P.σ F (Fin.castSucc jt) q β : ℝ) * x β with hw
  set c : Fin o.r → ℝ :=
    (invQ o.r (ghat o t P.σ F (Fin.castSucc jt))).map (fun q : ℚ => (q : ℝ)) *ᵥ w with hc
  set y : Fin (nH o) → ℝ := fun a => ∑ q, if a = finProdFinEquiv (i, q) then c q else 0 with hy
  -- (1) `M_i x = Σ_q Y_{(i,q)} c_q`
  have hMx : ∀ α, ∑ β, ((mEnt o t P.σ F i α β : ℚ) : ℝ) * x β =
      ∑ q, (yvec o t F jt (finProdFinEquiv (i, q)) α : ℝ) * c q := by
    intro α
    simp only [hM]
    push_cast
    rw [exc_triple]
    rfl
  -- (2) the Gram matrix of the images (A17a (ii))
  have hgY : ∀ q q', ∑ α, (yvec o t F jt (finProdFinEquiv (i, q)) α : ℝ) *
        (yvec o t F jt (finProdFinEquiv (i, q')) α : ℝ) =
      ∑ k, (F jt k (finProdFinEquiv (i, q)) : ℝ) * (F jt k (finProdFinEquiv (i, q')) : ℝ) := by
    intro q q'
    have h := (H_zvec_yvec_gram o t 0 F).2.1 jt jt (finProdFinEquiv (i, q))
      (finProdFinEquiv (i, q'))
    rw [if_pos rfl] at h
    exact_mod_cast h
  have he : ∀ k, ∑ a, (F jt k a : ℝ) * y a = ∑ q, (F jt k (finProdFinEquiv (i, q)) : ℝ) * c q :=
    fun k => exc_embed (fun q => finProdFinEquiv (i, q)) c y (fun _ => rfl)
      (fun a => (F jt k a : ℝ))
  have h1 : ∑ α, (∑ β, ((mEnt o t P.σ F i α β : ℚ) : ℝ) * x β) ^ 2 =
      ∑ k, (∑ a, (F jt k a : ℝ) * y a) ^ 2 := by
    simp only [hMx, he]
    rw [exc_sq_expand, exc_sq_expand]
    simp only [hgY]
  -- (3) the block of `H°` (A17b upper bracket)
  have hstep7 : y ⬝ᵥ (ptR Ho jt *ᵥ y) = c ⬝ᵥ (blkR o (ptR Ho jt) i *ᵥ c) := by
    have hin : ∀ a, (ptR Ho jt *ᵥ y) a = ∑ q', ptR Ho jt a (finProdFinEquiv (i, q')) * c q' :=
      fun a => exc_embed (fun q => finProdFinEquiv (i, q)) c y (fun _ => rfl)
        (fun b => ptR Ho jt a b)
    rw [dotProduct_comm]
    calc (ptR Ho jt *ᵥ y) ⬝ᵥ y = ∑ q, (ptR Ho jt *ᵥ y) (finProdFinEquiv (i, q)) * c q :=
          exc_embed (fun q => finProdFinEquiv (i, q)) c y (fun _ => rfl)
            (fun a => (ptR Ho jt *ᵥ y) a)
      _ = ∑ q, c q * ∑ q', blkR o (ptR Ho jt) i q q' * c q' := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [hin]
          exact (mul_comm _ _).trans rfl
      _ = _ := rfl
  have h2 : ∑ k, (∑ a, (F jt k a : ℝ) * y a) ^ 2 ≤ c ⬝ᵥ (blkR o (ptR Ho jt) i *ᵥ c) :=
    (hfac jt y).2.trans (le_of_eq hstep7)
  -- (4) the slack of A14 in `S_{j,i}`
  have hsR : c ⬝ᵥ (sR o t P.ε (ptR Ho) jt i *ᵥ c) =
      c ⬝ᵥ (gR o t (ptR Ho) jt *ᵥ c) + (P.ε : ℝ) * (c ⬝ᵥ c) -
        c ⬝ᵥ (blkR o (ptR Ho jt) i *ᵥ c) := by
    have e : sR o t P.ε (ptR Ho) jt i = gR o t (ptR Ho) jt +
        (P.ε : ℝ) • (1 : Matrix (Fin o.r) (Fin o.r) ℝ) - blkR o (ptR Ho jt) i := by
      ext q q'
      by_cases hq : q = q'
      · subst hq; simp [sR]
      · simp [sR, hq, Matrix.one_apply_ne hq]
    rw [e, Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  have h3 : ((P.lam * P.ε / 2 : ℚ) : ℝ) * (c ⬝ᵥ c) ≤
      c ⬝ᵥ (gR o t (ptR Ho) jt *ᵥ c) + (P.ε : ℝ) * (c ⬝ᵥ c) -
        c ⬝ᵥ (blkR o (ptR Ho jt) i *ᵥ c) := (hs2 jt i c).trans_eq hsR
  -- (5) the layer comparison and Cauchy–Schwarz
  obtain ⟨h4, hL2⟩ := exc_layer o t F (ptR Ho) hτR0 hfac hgram0 jt c
  have h5 := exc_cs (fun q β => (zvec o t 0 F (Fin.castSucc jt) q β : ℝ)) c
  have h6 := hL2.trans hΓ
  -- (6) `‖Ẑ_j c‖² = cᵀ Gram(Z_j) c + ε‖c‖²`
  have h8 := exc_gram_shift (fun q β => (zvec o t P.σ F (Fin.castSucc jt) q β : ℝ))
    (fun q β => (zvec o t 0 F (Fin.castSucc jt) q β : ℝ)) (P.ε : ℝ) hrelR c
  -- (7) projection: `‖Ẑ_j c‖² = ⟨Ẑ_j c, x⟩ ≤ ‖x‖²`
  have hGr : ∀ q q', (ghat o t P.σ F (Fin.castSucc jt)).map (fun q : ℚ => (q : ℝ)) q q' =
      ∑ β, (zvec o t P.σ F (Fin.castSucc jt) q β : ℝ) *
        (zvec o t P.σ F (Fin.castSucc jt) q' β : ℝ) := by
    intro q q'
    simp only [Matrix.map_apply, ghat]
    push_cast
    rfl
  have hU1 : ∑ β, (∑ q, (zvec o t P.σ F (Fin.castSucc jt) q β : ℝ) * c q) ^ 2 =
      c ⬝ᵥ ((ghat o t P.σ F (Fin.castSucc jt)).map (fun q : ℚ => (q : ℝ)) *ᵥ c) := by
    rw [exc_sq_expand, exc_quad]
    simp only [hGr]
  have hGc : (ghat o t P.σ F (Fin.castSucc jt)).map (fun q : ℚ => (q : ℝ)) *ᵥ c = w := by
    rw [hc, Matrix.mulVec_mulVec, hmulR, Matrix.one_mulVec]
  have hU2 : c ⬝ᵥ w = ∑ β, (∑ q, (zvec o t P.σ F (Fin.castSucc jt) q β : ℝ) * c q) * x β := by
    simp only [dotProduct, hw, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun q _ => by ring
  have h9 := exc_proj (fun β => ∑ q, (zvec o t P.σ F (Fin.castSucc jt) q β : ℝ) * c q) x
    (by rw [hU1, hGc, hU2])
  exact exc_arith h1 h2 h3 h4 h5 h6 h7 h8 h9 hτR0 hτR1 (hdot0 c)

/-- **[PROVED] A15** under the frozen name (same statement as `extract_contr_proof`). -/
theorem extract_contr
    (H_reg_trace_bound : ∀ (o : ObjRepT V d) (hnd : (o.ent.map Prod.fst).Nodup) (t : ℕ)
      (hccp : o.LayerCCP t) {ε θ' : ℝ} (hε : 0 ≤ ε) (H : PtR o t) (hF : RegFeas o t ε θ' H)
      (j : ℕ) (hj : j ≤ t),
      (gR o t H j).trace ≤
        (1 + 1 / ((t : ℝ) + 1)) ^ (2 * j) * (∑ p, ((o.f p : ℚ) : ℝ) ^ 2 + j * ε * o.r))
    (H_valR_nonneg : ∀ (o : ObjRepT V d) (t : ℕ) (H : PtR o t) (hH : ∀ j, QPSD (H j)),
      0 ≤ valR o t H)
    (H_mix_slack : ∀ (o : ObjRepT V d) (t : ℕ) {η₀ : ℚ} (hη : 0 < η₀) (Hf : Pt o t)
      (hF : RegFeas o t (prmOf o t η₀).ε 0 (ptR Hf)),
      (∀ j x, ((prmOf o t η₀).lam * (prmOf o t η₀).ε / 2 : ℚ) * (x ⬝ᵥ x) ≤
          x ⬝ᵥ (ptR (hoPt o t (prmOf o t η₀) Hf) j *ᵥ x)) ∧
        (∀ j i x, ((prmOf o t η₀).lam * (prmOf o t η₀).ε / 2 : ℚ) * (x ⬝ᵥ x) ≤
          x ⬝ᵥ (sR o t (prmOf o t η₀).ε (ptR (hoPt o t (prmOf o t η₀) Hf)) j i *ᵥ x)) ∧
        (1 - ((prmOf o t η₀).lam : ℝ)) * valR o t (ptR Hf) ≤
          valR o t (ptR (hoPt o t (prmOf o t η₀) Hf)))
    (H_zvec_yvec_gram : ∀ (o : ObjRepT V d) (t : ℕ) (s : ℚ)
      (F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ),
      (∀ (j j' : Fin (t + 1)) (q q' : Fin o.r),
        ∑ α, zvec o t s F j q α * zvec o t s F j' q' α =
          if j = j' then
            (∑ k, zcoord o t F j k q * zcoord o t F j k q') + (if q = q' then s * s else 0) +
              (if (j : ℕ) = 0 then o.f q * o.f q' else 0)
          else 0) ∧
      (∀ (j j' : Fin t) (a b : Fin (nH o)),
        ∑ α, yvec o t F j a α * yvec o t F j' b α =
          if j = j' then ∑ k, F j k a * F j k b else 0) ∧
      (∀ (j : Fin t) (a : Fin (nH o)) (j' : Fin (t + 1)) (q : Fin o.r),
        ∑ α, yvec o t F j a α * zvec o t s F j' q α =
          if (j : ℕ) + 1 = j' then ∑ k, F j k a * zcoord o t F j' k q else 0) ∧
      (∀ q : Fin o.r, zvec o t 0 F 0 q = fun α => o.f q * uvec o t α) ∧
      (∀ (j : Fin t) (p : Fin o.r),
        zvec o t 0 F j.succ p = fun α => ∑ a, vmat o j p a * yvec o t F j a α))
    (H_facQ_bracket : ∀ {n : ℕ} {τ : ℚ} (hτ : 0 < τ) (hτ1 : τ ≤ 1)
      (H : Matrix (Fin n) (Fin n) ℚ) (hH : QPSD (H.map (fun q : ℚ => (q : ℝ)))) (x : Fin n → ℝ),
      (1 - (τ : ℝ)) * (x ⬝ᵥ (H.map (fun q : ℚ => (q : ℝ)) *ᵥ x)) ≤
          ∑ k, (∑ a, (facQ τ H k a : ℝ) * x a) ^ 2 ∧
        ∑ k, (∑ a, (facQ τ H k a : ℝ) * x a) ^ 2 ≤ x ⬝ᵥ (H.map (fun q : ℚ => (q : ℝ)) *ᵥ x))
    (o : ObjRepT V d) (hnd : (o.ent.map Prod.fst).Nodup) (t : ℕ)
    (hccp : o.LayerCCP t) {η₀ : ℚ} (hη : 0 < η₀) (Hf : Pt o t)
    (hF : RegFeas o t (prmOf o t η₀).ε 0 (ptR Hf)) (i : Fin o.ent.length) :
    IsContrQ (mEnt o t (prmOf o t η₀).σ (facs o t (prmOf o t η₀) Hf) i) :=
  extract_contr_proof H_reg_trace_bound H_valR_nonneg H_mix_slack H_zvec_yvec_gram H_facQ_bracket
    o hnd t hccp hη Hf hF i

end Obj

end CritFPTAS.LOPerc.N
