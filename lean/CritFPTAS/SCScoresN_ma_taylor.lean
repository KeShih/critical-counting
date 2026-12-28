import CritFPTAS.SCScoresSubDefs

/-!
# SC-SCORES shared sub-node `ma_taylor` (proof; obligation `scclkhard`, round 1)

Proves the frozen statement `SCScores.MATaylorStmt` (`SCScoresSubDefs.lean`, frozen sha256
`3d22a5d15823e17b8f0ab709e064d2bfaa3973789e0f306408aab90b7724ed90`; node `ma_taylor` of
`SCScoresSubNodes.lean:22`). Imports only the sorry-free definitions module `SCScoresSubDefs`
(which imports `SCScoresDefs`). No `may_assume` inputs.

Source (scores.md): "The required analytic input on the entire real cube is `‖z‖_∞+‖H₂‖_op ≤ C`.
… The diagonal label Hessian entry is `−z_i²` by multiaffinity"; "Here we used the Lipschitz bound
on `z`."

Route (one real variable, along the segment `w_t = u + tδ`, `δ = v − u`, which stays in the cube):
* `N.ma_taylor_hasDerivAt_maDer`: `d/dt ∂_A F(w_t) = Σ_{k∈X∖A} δ_k ∂_{A∪{k}} F(w_t)` (product rule
  `HasDerivAt.fun_finsetProd`, the swap `Finset.sum_comm'`);
* `N.ma_taylor_hasDerivAt_log`: `d/dt log F(w_t) = Σ_i z_i(w_t) δ_i` (where `F(w_t) ≠ 0`);
* `N.ma_taylor_hasDerivAt_maZ`: `d/dt z_i(w_t) = Σ_k (H₂)_{ik}(w_t) δ_k` for `i ∈ X` (quotient rule;
  the diagonal entry `−z_i²` because `∂_i∂_i F = 0`);
* `N.ma_taylor_maH_symm`, `N.ma_taylor_bilin`: `(aᵀH₂b)² ≤ (C₀‖a‖²)(C₀‖b‖²)` from the absolute row
  sums (Cauchy–Schwarz on `X × X` with weights `|H_ik|`; column sums by symmetry — the Schur test);
* `N.ma_taylor_line` (Taylor): `|φ'(t) − φ'(0)| ≤ C₀‖δ‖²t` (`norm_image_sub_le_of_norm_deriv_le_segment'`),
  then the mean value theorem (`exists_hasDerivAt_eq_slope`) for `φ(t) − tφ'(0) ∓ C₀‖δ‖²t²/2`;
  (Lipschitz): the mean value theorem for `ψ(t) = Σ_i e_i z_i(w_t)`, `e = z(v) − z(u)`, gives
  `‖e‖² = eᵀH₂(w_ξ)δ`, hence `‖e‖⁴ ≤ C₀²‖e‖²‖δ‖²`.

Reused: `SCScores.maDer_empty`; Mathlib `HasDerivAt.fun_finsetProd`, `HasDerivAt.fun_sum`,
`HasDerivAt.const_mul`, `HasDerivAt.mul_const`, `HasDerivAt.div`, `HasDerivAt.log`,
`Finset.sum_comm'`, `Finset.pair_comm`, `Finset.sum_eq_add_sum_sdiff_singleton_of_mem`,
`Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul`, `Finset.sum_product`, `Finset.sum_product_right`,
`norm_image_sub_le_of_norm_deriv_le_segment'`, `exists_hasDerivAt_eq_slope`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS.SCScores.N

open Finset

section ma_taylor_aux

variable {ι : Type} [DecidableEq ι]

/-- Product rule along a line: `d/ds ∏_{i∈S}(u_i + sδ_i) = Σ_{k∈S} δ_k ∏_{i∈S∖{k}}(u_i + tδ_i)`. -/
theorem ma_taylor_hasDerivAt_prod (S : Finset ι) (u δ : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s => ∏ i ∈ S, (u i + s * δ i))
      (∑ k ∈ S, δ k * ∏ i ∈ S.erase k, (u i + t * δ i)) t := by
  have h : ∀ i ∈ S, HasDerivAt (fun s => u i + s * δ i) (δ i) t := by
    intro i _
    simpa using ((hasDerivAt_id t).mul_const (δ i)).const_add (u i)
  refine (HasDerivAt.fun_finsetProd (f := fun i s => u i + s * δ i) (f' := δ) h).congr_deriv ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_eq_mul, mul_comm]

/-- **Directional derivative of `∂_A F` along a line**: `t ↦ ∂_A F(u + tδ)` has derivative
`Σ_{k∈X∖A} δ_k ∂_{A∪{k}}F(u + tδ)`. -/
theorem ma_taylor_hasDerivAt_maDer (X : Finset ι) (c : Finset ι → ℝ) (A : Finset ι)
    (u δ : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s => maDer X c A (fun j => u j + s * δ j))
      (∑ k ∈ X \ A, δ k * maDer X c (insert k A) (fun j => u j + t * δ j)) t := by
  unfold maDer
  have hD : ∀ D ∈ X.powerset.filter (fun D => A ⊆ D),
      HasDerivAt (fun s => c D * ∏ i ∈ D \ A, (u i + s * δ i))
        (c D * ∑ k ∈ D \ A, δ k * ∏ i ∈ (D \ A).erase k, (u i + t * δ i)) t :=
    fun D _ => (ma_taylor_hasDerivAt_prod (D \ A) u δ t).const_mul (c D)
  refine (HasDerivAt.fun_sum hD).congr_deriv ?_
  simp_rw [Finset.mul_sum]
  have hswap : ∀ (D : Finset ι) (k : ι),
      D ∈ X.powerset.filter (fun D => A ⊆ D) ∧ k ∈ D \ A ↔
        D ∈ X.powerset.filter (fun D => insert k A ⊆ D) ∧ k ∈ X \ A := by
    intro D k
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_sdiff, Finset.insert_subset_iff]
    constructor
    · rintro ⟨⟨hDX, hAD⟩, hkD, hkA⟩
      exact ⟨⟨hDX, hkD, hAD⟩, hDX hkD, hkA⟩
    · rintro ⟨⟨hDX, hkD, hAD⟩, -, hkA⟩
      exact ⟨⟨hDX, hAD⟩, hkD, hkA⟩
  rw [Finset.sum_comm' hswap]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun D _ => ?_
  have hset : (D \ A).erase k = D \ insert k A := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert]
    tauto
  rw [hset]
  ring

/-- `H₂` is symmetric (`Finset.pair_comm`). -/
theorem ma_taylor_maH_symm (X : Finset ι) (c : Finset ι → ℝ) (u : ι → ℝ) (i j : ι) :
    maH X c u i j = maH X c u j i := by
  unfold maH
  by_cases h : i = j
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h), Finset.pair_comm, mul_comm]

/-- `d/dt log F(u + tδ) = Σ_i z_i(u + tδ) δ_i`, where `F(u + tδ) ≠ 0`. -/
theorem ma_taylor_hasDerivAt_log (X : Finset ι) (c : Finset ι → ℝ) (u δ : ι → ℝ) (t : ℝ)
    (hP : maEval X c (fun j => u j + t * δ j) ≠ 0) :
    HasDerivAt (fun s => Real.log (maEval X c (fun j => u j + s * δ j)))
      (∑ i ∈ X, maZ X c (fun j => u j + t * δ j) i * δ i) t := by
  have h0 := ma_taylor_hasDerivAt_maDer X c ∅ u δ t
  simp only [maDer_empty, Finset.sdiff_empty, Finset.insert_empty] at h0
  convert h0.log hP using 1
  unfold maZ maT
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- **Derivative of the score along a line**: for `i ∈ X`,
`d/dt z_i(u + tδ) = Σ_k (H₂)_{ik}(u + tδ) δ_k`, where `F(u + tδ) ≠ 0`. -/
theorem ma_taylor_hasDerivAt_maZ (X : Finset ι) (c : Finset ι → ℝ) (u δ : ι → ℝ) (t : ℝ)
    (hP : maEval X c (fun j => u j + t * δ j) ≠ 0) {i : ι} (hi : i ∈ X) :
    HasDerivAt (fun s => maZ X c (fun j => u j + s * δ j) i)
      (∑ k ∈ X, maH X c (fun j => u j + t * δ j) i k * δ k) t := by
  have h0 := ma_taylor_hasDerivAt_maDer X c ∅ u δ t
  simp only [maDer_empty, Finset.sdiff_empty, Finset.insert_empty] at h0
  have h1 := ma_taylor_hasDerivAt_maDer X c {i} u δ t
  have hq := h1.div h0 hP
  unfold maZ maT
  refine hq.congr_deriv ?_
  symm
  generalize (fun j => u j + t * δ j) = L at hP ⊢
  have hii : maH X c L i i = -(maDer X c {i} L / maEval X c L) ^ 2 := by
    simp [maH, maZ, maT]
  have hoff : ∀ k ∈ X \ {i}, maH X c L i k * δ k =
      δ k * maDer X c (insert k {i}) L / maEval X c L -
        maDer X c {i} L / maEval X c L * (δ k * maDer X c {k} L / maEval X c L) := by
    intro k hk
    have hik : i ≠ k := fun h => (Finset.mem_sdiff.1 hk).2 (Finset.mem_singleton.2 h.symm)
    simp only [maH, maZ, maT, if_neg hik]
    rw [Finset.pair_comm i k]
    ring
  have hoffsum : ∑ k ∈ X \ {i}, maH X c L i k * δ k =
      (∑ k ∈ X \ {i}, δ k * maDer X c (insert k {i}) L) / maEval X c L -
        maDer X c {i} L / maEval X c L *
          ((∑ k ∈ X \ {i}, δ k * maDer X c {k} L) / maEval X c L) := by
    rw [Finset.sum_div, Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl hoff
  rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem hi (fun k => maH X c L i k * δ k),
    Finset.sum_eq_add_sum_sdiff_singleton_of_mem hi (fun k => δ k * maDer X c {k} L),
    hoffsum, hii]
  field_simp
  ring

/-- **Schur / Cauchy–Schwarz bilinear bound**: if the absolute row sums of `H₂(p)` over `X` are at
most `C₀`, then `(Σ_i a_i Σ_k (H₂)_{ik} b_k)² ≤ (C₀‖a‖²)(C₀‖b‖²)`. -/
theorem ma_taylor_bilin (X : Finset ι) (c : Finset ι → ℝ) (p : ι → ℝ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hrow : ∀ i ∈ X, ∑ j ∈ X, |maH X c p i j| ≤ C₀) (a b : ι → ℝ) :
    (∑ i ∈ X, a i * ∑ k ∈ X, maH X c p i k * b k) ^ 2 ≤
      (C₀ * ∑ i ∈ X, a i ^ 2) * (C₀ * ∑ k ∈ X, b k ^ 2) := by
  have hcol : ∀ k ∈ X, ∑ i ∈ X, |maH X c p i k| ≤ C₀ := by
    intro k hk
    calc ∑ i ∈ X, |maH X c p i k| = ∑ i ∈ X, |maH X c p k i| :=
          Finset.sum_congr rfl fun i _ => by rw [ma_taylor_maH_symm]
      _ ≤ C₀ := hrow k hk
  have h1 : |∑ i ∈ X, a i * ∑ k ∈ X, maH X c p i k * b k| ≤
      ∑ q ∈ X ×ˢ X, |maH X c p q.1 q.2| * |a q.1| * |b q.2| := by
    rw [Finset.sum_product]
    dsimp only
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)).trans ?_
    rw [Finset.mul_sum]
    refine le_of_eq (Finset.sum_congr rfl fun k _ => ?_)
    rw [abs_mul]
    ring
  have h2 : (∑ q ∈ X ×ˢ X, |maH X c p q.1 q.2| * |a q.1| * |b q.2|) ^ 2 ≤
      (∑ q ∈ X ×ˢ X, |maH X c p q.1 q.2| * a q.1 ^ 2) *
        ∑ q ∈ X ×ˢ X, |maH X c p q.1 q.2| * b q.2 ^ 2 := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun q _ => ?_) (fun q _ => ?_)
      (fun q _ => ?_)
    · exact mul_nonneg (abs_nonneg _) (sq_nonneg _)
    · exact mul_nonneg (abs_nonneg _) (sq_nonneg _)
    · apply le_of_eq
      have e1 : |a q.1| ^ 2 = a q.1 ^ 2 := sq_abs _
      have e2 : |b q.2| ^ 2 = b q.2 ^ 2 := sq_abs _
      rw [mul_pow, mul_pow, e1, e2]
      ring
  have h3 : ∑ q ∈ X ×ˢ X, |maH X c p q.1 q.2| * a q.1 ^ 2 ≤ C₀ * ∑ i ∈ X, a i ^ 2 := by
    rw [Finset.sum_product, Finset.mul_sum]
    dsimp only
    refine Finset.sum_le_sum fun i hi => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hrow i hi) (sq_nonneg _)
  have h4 : ∑ q ∈ X ×ˢ X, |maH X c p q.1 q.2| * b q.2 ^ 2 ≤ C₀ * ∑ k ∈ X, b k ^ 2 := by
    rw [Finset.sum_product_right, Finset.mul_sum]
    dsimp only
    refine Finset.sum_le_sum fun k hk => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hcol k hk) (sq_nonneg _)
  have h0 : 0 ≤ ∑ q ∈ X ×ˢ X, |maH X c p q.1 q.2| * b q.2 ^ 2 :=
    Finset.sum_nonneg fun q _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have hA : 0 ≤ C₀ * ∑ i ∈ X, a i ^ 2 :=
    mul_nonneg hC₀ (Finset.sum_nonneg fun i _ => sq_nonneg _)
  calc (∑ i ∈ X, a i * ∑ k ∈ X, maH X c p i k * b k) ^ 2
      = |∑ i ∈ X, a i * ∑ k ∈ X, maH X c p i k * b k| ^ 2 := (sq_abs _).symm
    _ ≤ (∑ q ∈ X ×ˢ X, |maH X c p q.1 q.2| * |a q.1| * |b q.2|) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ ≤ _ := h2
    _ ≤ _ := mul_le_mul h3 h4 h0 hA

/-- **Taylor and Lipschitz bounds along one segment** `t ↦ u + tδ`, `t ∈ [0,1]`, given `F > 0`
and absolute row sums of `H₂` at most `C₀` on the segment. -/
theorem ma_taylor_line (X : Finset ι) (c : Finset ι → ℝ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (u δ : ι → ℝ)
    (hpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < maEval X c (fun j => u j + t * δ j))
    (hrow : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i ∈ X,
      ∑ j ∈ X, |maH X c (fun j => u j + t * δ j) i j| ≤ C₀) :
    |Real.log (maEval X c (fun j => u j + 1 * δ j)) -
          Real.log (maEval X c (fun j => u j + 0 * δ j)) -
        ∑ i ∈ X, maZ X c (fun j => u j + 0 * δ j) i * δ i| ≤ C₀ / 2 * ∑ i ∈ X, δ i ^ 2 ∧
      ∑ i ∈ X, (maZ X c (fun j => u j + 1 * δ j) i - maZ X c (fun j => u j + 0 * δ j) i) ^ 2 ≤
        C₀ ^ 2 * ∑ i ∈ X, δ i ^ 2 := by
  have hP : ∀ t ∈ Set.Icc (0 : ℝ) 1, maEval X c (fun j => u j + t * δ j) ≠ 0 :=
    fun t ht => (hpos t ht).ne'
  have hδ0 : 0 ≤ ∑ i ∈ X, δ i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hK0 : 0 ≤ C₀ * ∑ i ∈ X, δ i ^ 2 := mul_nonneg hC₀ hδ0
  constructor
  · -- Taylor: `D = φ'`, `D' = φ''`.
    let D : ℝ → ℝ := fun s => ∑ i ∈ X, maZ X c (fun j => u j + s * δ j) i * δ i
    let D' : ℝ → ℝ := fun s =>
      ∑ i ∈ X, δ i * ∑ k ∈ X, maH X c (fun j => u j + s * δ j) i k * δ k
    have hDd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt D (D' t) t := by
      intro t ht
      have h := HasDerivAt.fun_sum (u := X)
        (fun i hi => (ma_taylor_hasDerivAt_maZ X c u δ t (hP t ht) hi).mul_const (δ i))
      refine h.congr_deriv ?_
      simp only [D']
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hD'le : ∀ t ∈ Set.Icc (0 : ℝ) 1, |D' t| ≤ C₀ * ∑ i ∈ X, δ i ^ 2 := by
      intro t ht
      have hb := ma_taylor_bilin X c _ hC₀ (hrow t ht) δ δ
      have h2 : (D' t) ^ 2 ≤ (C₀ * ∑ i ∈ X, δ i ^ 2) ^ 2 := by
        rw [sq (C₀ * ∑ i ∈ X, δ i ^ 2)]
        exact hb
      have h3 := sq_le_sq.1 h2
      rwa [abs_of_nonneg hK0] at h3
    have hA : ∀ t ∈ Set.Icc (0 : ℝ) 1, |D t - D 0| ≤ (C₀ * ∑ i ∈ X, δ i ^ 2) * t := by
      intro t ht
      have h := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := 1) (f := D) (f' := D')
        (C := C₀ * ∑ i ∈ X, δ i ^ 2) (fun x hx => (hDd x hx).hasDerivWithinAt)
        (fun x hx => by
          rw [Real.norm_eq_abs]
          exact hD'le x (Set.Ico_subset_Icc_self hx)) t ht
      rw [Real.norm_eq_abs, sub_zero] at h
      linarith
    -- the two comparison functions `φ(t) − tφ'(0) ∓ Kt²/2`
    have hg : ∀ σ : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun s => Real.log (maEval X c (fun j => u j + s * δ j)) - s * D 0 -
            σ * (C₀ * ∑ i ∈ X, δ i ^ 2) / 2 * (s * s))
          (D t - D 0 - σ * (C₀ * ∑ i ∈ X, δ i ^ 2) * t) t := by
      intro σ t ht
      have h := ((ma_taylor_hasDerivAt_log X c u δ t (hP t ht)).sub
        ((hasDerivAt_id' t).mul_const (D 0))).sub
          (((hasDerivAt_id' t).mul (hasDerivAt_id' t)).const_mul
            (σ * (C₀ * ∑ i ∈ X, δ i ^ 2) / 2))
      refine h.congr_deriv ?_
      simp only [D]
      ring
    have hmvt : ∀ σ : ℝ, ∃ ξ ∈ Set.Ioo (0 : ℝ) 1,
        D ξ - D 0 - σ * (C₀ * ∑ i ∈ X, δ i ^ 2) * ξ =
          (Real.log (maEval X c (fun j => u j + 1 * δ j)) - 1 * D 0 -
                σ * (C₀ * ∑ i ∈ X, δ i ^ 2) / 2 * (1 * 1) -
              (Real.log (maEval X c (fun j => u j + 0 * δ j)) - 0 * D 0 -
                σ * (C₀ * ∑ i ∈ X, δ i ^ 2) / 2 * (0 * 0))) / (1 - 0) := by
      intro σ
      exact exists_hasDerivAt_eq_slope
        (fun s => Real.log (maEval X c (fun j => u j + s * δ j)) - s * D 0 -
            σ * (C₀ * ∑ i ∈ X, δ i ^ 2) / 2 * (s * s))
        (fun t => D t - D 0 - σ * (C₀ * ∑ i ∈ X, δ i ^ 2) * t) zero_lt_one
        (fun t ht => (hg σ t ht).continuousAt.continuousWithinAt)
        (fun t ht => hg σ t (Set.Ioo_subset_Icc_self ht))
    obtain ⟨ξ₁, hξ₁, e₁⟩ := hmvt 1
    obtain ⟨ξ₂, hξ₂, e₂⟩ := hmvt (-1)
    obtain ⟨a₁l, a₁u⟩ := abs_le.1 (hA ξ₁ (Set.Ioo_subset_Icc_self hξ₁))
    obtain ⟨a₂l, a₂u⟩ := abs_le.1 (hA ξ₂ (Set.Ioo_subset_Icc_self hξ₂))
    rw [sub_zero, div_one] at e₁ e₂
    have hξ₁0 := hξ₁.1
    have hξ₂0 := hξ₂.1
    have hup : Real.log (maEval X c (fun j => u j + 1 * δ j)) -
        Real.log (maEval X c (fun j => u j + 0 * δ j)) - D 0 ≤
          C₀ / 2 * ∑ i ∈ X, δ i ^ 2 := by
      linarith
    have hlo : -(C₀ / 2 * ∑ i ∈ X, δ i ^ 2) ≤
        Real.log (maEval X c (fun j => u j + 1 * δ j)) -
          Real.log (maEval X c (fun j => u j + 0 * δ j)) - D 0 := by
      linarith
    exact abs_le.2 ⟨hlo, hup⟩
  · -- Lipschitz: `ψ(t) = Σ_i e_i z_i(u + tδ)`.
    let e : ι → ℝ := fun i =>
      maZ X c (fun j => u j + 1 * δ j) i - maZ X c (fun j => u j + 0 * δ j) i
    have hψ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun s => ∑ i ∈ X, e i * maZ X c (fun j => u j + s * δ j) i)
          (∑ i ∈ X, e i * ∑ k ∈ X, maH X c (fun j => u j + t * δ j) i k * δ k) t := by
      intro t ht
      exact HasDerivAt.fun_sum
        (fun i hi => (ma_taylor_hasDerivAt_maZ X c u δ t (hP t ht) hi).const_mul (e i))
    obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope
      (fun s => ∑ i ∈ X, e i * maZ X c (fun j => u j + s * δ j) i)
      (fun t => ∑ i ∈ X, e i * ∑ k ∈ X, maH X c (fun j => u j + t * δ j) i k * δ k)
      zero_lt_one (fun t ht => (hψ t ht).continuousAt.continuousWithinAt)
      (fun t ht => hψ t (Set.Ioo_subset_Icc_self ht))
    have hE : ∑ i ∈ X, e i * maZ X c (fun j => u j + 1 * δ j) i -
        ∑ i ∈ X, e i * maZ X c (fun j => u j + 0 * δ j) i = ∑ i ∈ X, e i ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hξeq' : ∑ i ∈ X, e i * ∑ k ∈ X, maH X c (fun j => u j + ξ * δ j) i k * δ k =
        ∑ i ∈ X, e i ^ 2 := by
      rw [← hE]
      have h := hξeq
      simp only [sub_zero, div_one] at h
      exact h
    have hb := ma_taylor_bilin X c _ hC₀ (hrow ξ (Set.Ioo_subset_Icc_self hξ)) e δ
    rw [hξeq'] at hb
    show ∑ i ∈ X, e i ^ 2 ≤ C₀ ^ 2 * ∑ i ∈ X, δ i ^ 2
    have hE0 : 0 ≤ ∑ i ∈ X, e i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    rcases hE0.eq_or_lt with h | h
    · rw [← h]
      exact mul_nonneg (sq_nonneg _) hδ0
    · have hmul : (∑ i ∈ X, e i ^ 2) * (∑ i ∈ X, e i ^ 2) ≤
          (∑ i ∈ X, e i ^ 2) * (C₀ ^ 2 * ∑ i ∈ X, δ i ^ 2) := by
        calc (∑ i ∈ X, e i ^ 2) * (∑ i ∈ X, e i ^ 2) = (∑ i ∈ X, e i ^ 2) ^ 2 := (sq _).symm
          _ ≤ (C₀ * ∑ i ∈ X, e i ^ 2) * (C₀ * ∑ i ∈ X, δ i ^ 2) := hb
          _ = (∑ i ∈ X, e i ^ 2) * (C₀ ^ 2 * ∑ i ∈ X, δ i ^ 2) := by ring
      exact le_of_mul_le_mul_left hmul h

end ma_taylor_aux

/-- **ma_taylor** (frozen `SCScores.MATaylorStmt`). scores.md: "The required analytic input on the
entire real cube is `‖z‖_∞+‖H₂‖_op ≤ C`. … The diagonal label Hessian entry is `−z_i²` by
multiaffinity"; "Here we used the Lipschitz bound on `z`." -/
theorem ma_taylor : MATaylorStmt := by
  intro C₀ hC₀ ι _ _ X c hB u hu v hv
  obtain ⟨hpos, -, hrow⟩ := hB
  have hLc : ∀ t ∈ Set.Icc (0 : ℝ) 1, (fun j => u j + t * (v j - u j)) ∈ cube X := by
    intro t ht i hi
    obtain ⟨h0, h1⟩ := ht
    obtain ⟨hu0, hu1⟩ := hu i hi
    obtain ⟨hv0, hv1⟩ := hv i hi
    constructor <;> nlinarith
  have h := ma_taylor_line X c hC₀ u (fun j => v j - u j)
    (fun t ht => hpos _ (hLc t ht)) (fun t ht => hrow _ (hLc t ht))
  have hL0 : (fun j => u j + (0 : ℝ) * (v j - u j)) = u := by funext j; ring
  have hL1 : (fun j => u j + (1 : ℝ) * (v j - u j)) = v := by funext j; ring
  rw [hL0, hL1] at h
  exact h

/-- The node lemma under the name requested by the round-1 prover task (same type as `ma_taylor`). -/
theorem ma_taylor_proof : MATaylorStmt := ma_taylor

end CritFPTAS.SCScores.N
