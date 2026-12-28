import CritFPTAS.SCScoresSubDefs

/-!
# SC-SCORES node `b10` (proof; obligation `scclkhard`)

Proves `SCScores.B10Stmt` (`SCScoresDefs.lean:270`, `SCScoresNodes.lean:60`, `proof/scores.md:45`),
providing `SCScores.N.b10` (`PlanSig.b10`) and unconditional `SCScores.b10_proof`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCScores
namespace N

open Finset

/-! ## §1. Line derivatives and Taylor/Lipschitz bounds (`MATaylorStmt`) -/

section b10_taylor

variable {ι : Type} [DecidableEq ι]

/-- Product rule along a line (`proof/scores.md:5`). -/
theorem b10_hasDerivAt_prod (S : Finset ι) (u δ : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s => ∏ i ∈ S, (u i + s * δ i))
      (∑ k ∈ S, δ k * ∏ i ∈ S.erase k, (u i + t * δ i)) t := by
  have h : ∀ i ∈ S, HasDerivAt (fun s => u i + s * δ i) (δ i) t := by
    intro i _
    simpa using ((hasDerivAt_id t).mul_const (δ i)).const_add (u i)
  refine (HasDerivAt.fun_finsetProd (f := fun i s => u i + s * δ i) (f' := δ) h).congr_deriv ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_eq_mul, mul_comm]

/-- Directional derivative of `∂_A F` along a line (`SCScoresDefs.lean:66`). -/
theorem b10_hasDerivAt_maDer (X : Finset ι) (c : Finset ι → ℝ) (A : Finset ι)
    (u δ : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s => maDer X c A (fun j => u j + s * δ j))
      (∑ k ∈ X \ A, δ k * maDer X c (insert k A) (fun j => u j + t * δ j)) t := by
  unfold maDer
  have hD : ∀ D ∈ X.powerset.filter (fun D => A ⊆ D),
      HasDerivAt (fun s => c D * ∏ i ∈ D \ A, (u i + s * δ i))
        (c D * ∑ k ∈ D \ A, δ k * ∏ i ∈ (D \ A).erase k, (u i + t * δ i)) t :=
    fun D _ => (b10_hasDerivAt_prod (D \ A) u δ t).const_mul (c D)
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

/-- Symmetry of the label Hessian `H₂` (`SCScoresDefs.lean:83`). -/
theorem b10_maH_symm (X : Finset ι) (c : Finset ι → ℝ) (u : ι → ℝ) (i j : ι) :
    maH X c u i j = maH X c u j i := by
  unfold maH
  by_cases h : i = j
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h), Finset.pair_comm, mul_comm]

/-- Derivative of `log F` along a line (`proof/scores.md:5`). -/
theorem b10_hasDerivAt_log (X : Finset ι) (c : Finset ι → ℝ) (u δ : ι → ℝ) (t : ℝ)
    (hP : maEval X c (fun j => u j + t * δ j) ≠ 0) :
    HasDerivAt (fun s => Real.log (maEval X c (fun j => u j + s * δ j)))
      (∑ i ∈ X, maZ X c (fun j => u j + t * δ j) i * δ i) t := by
  have h0 := b10_hasDerivAt_maDer X c ∅ u δ t
  simp only [maDer_empty, Finset.sdiff_empty, Finset.insert_empty] at h0
  convert h0.log hP using 1
  unfold maZ maT
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- Derivative of the score `z_i` along a line (`proof/scores.md:5`). -/
theorem b10_hasDerivAt_maZ (X : Finset ι) (c : Finset ι → ℝ) (u δ : ι → ℝ) (t : ℝ)
    (hP : maEval X c (fun j => u j + t * δ j) ≠ 0) {i : ι} (hi : i ∈ X) :
    HasDerivAt (fun s => maZ X c (fun j => u j + s * δ j) i)
      (∑ k ∈ X, maH X c (fun j => u j + t * δ j) i k * δ k) t := by
  have h0 := b10_hasDerivAt_maDer X c ∅ u δ t
  simp only [maDer_empty, Finset.sdiff_empty, Finset.insert_empty] at h0
  have h1 := b10_hasDerivAt_maDer X c {i} u δ t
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

/-- Schur bilinear bound for the symmetric Hessian `H₂` (`proof/scores.md:17`). -/
theorem b10_bilin (X : Finset ι) (c : Finset ι → ℝ) (p : ι → ℝ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hrow : ∀ i ∈ X, ∑ j ∈ X, |maH X c p i j| ≤ C₀) (a b : ι → ℝ) :
    (∑ i ∈ X, a i * ∑ k ∈ X, maH X c p i k * b k) ^ 2 ≤
      (C₀ * ∑ i ∈ X, a i ^ 2) * (C₀ * ∑ k ∈ X, b k ^ 2) := by
  have hcol : ∀ k ∈ X, ∑ i ∈ X, |maH X c p i k| ≤ C₀ := by
    intro k hk
    calc ∑ i ∈ X, |maH X c p i k| = ∑ i ∈ X, |maH X c p k i| :=
          Finset.sum_congr rfl fun i _ => by rw [b10_maH_symm]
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
      rw [mul_pow, mul_pow, sq_abs (a q.1), sq_abs (b q.2)]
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

/-- Second-order Taylor and Lipschitz bounds along a segment (`SCScoresSubDefs.lean:34`). -/
theorem b10_line (X : Finset ι) (c : Finset ι → ℝ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (u δ : ι → ℝ)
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
  · let D : ℝ → ℝ := fun s => ∑ i ∈ X, maZ X c (fun j => u j + s * δ j) i * δ i
    let D' : ℝ → ℝ := fun s =>
      ∑ i ∈ X, δ i * ∑ k ∈ X, maH X c (fun j => u j + s * δ j) i k * δ k
    have hDd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt D (D' t) t := by
      intro t ht
      have h := HasDerivAt.fun_sum (u := X)
        (fun i hi => (b10_hasDerivAt_maZ X c u δ t (hP t ht) hi).mul_const (δ i))
      refine h.congr_deriv ?_
      simp only [D']
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hD'le : ∀ t ∈ Set.Icc (0 : ℝ) 1, |D' t| ≤ C₀ * ∑ i ∈ X, δ i ^ 2 := by
      intro t ht
      have hb := b10_bilin X c _ hC₀ (hrow t ht) δ δ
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
    have hg : ∀ σ : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun s => Real.log (maEval X c (fun j => u j + s * δ j)) - s * D 0 -
            σ * (C₀ * ∑ i ∈ X, δ i ^ 2) / 2 * (s * s))
          (D t - D 0 - σ * (C₀ * ∑ i ∈ X, δ i ^ 2) * t) t := by
      intro σ t ht
      have h := ((b10_hasDerivAt_log X c u δ t (hP t ht)).sub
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
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · let e : ι → ℝ := fun i =>
      maZ X c (fun j => u j + 1 * δ j) i - maZ X c (fun j => u j + 0 * δ j) i
    have hψ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun s => ∑ i ∈ X, e i * maZ X c (fun j => u j + s * δ j) i)
          (∑ i ∈ X, e i * ∑ k ∈ X, maH X c (fun j => u j + t * δ j) i k * δ k) t := by
      intro t ht
      exact HasDerivAt.fun_sum
        (fun i hi => (b10_hasDerivAt_maZ X c u δ t (hP t ht) hi).const_mul (e i))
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
      simpa using hξeq
    have hb := b10_bilin X c _ hC₀ (hrow ξ (Set.Ioo_subset_Icc_self hξ)) e δ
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

/-- Inline `MATaylorStmt` for the unconditional theorem (`SCScoresSubDefs.lean:34`). -/
theorem b10_ma_taylor : MATaylorStmt := by
  intro C₀ hC₀ ι _ _ X c hB u hu v hv
  obtain ⟨hpos, -, hrow⟩ := hB
  have hLc : ∀ t ∈ Set.Icc (0 : ℝ) 1, (fun j => u j + t * (v j - u j)) ∈ cube X := by
    intro t ht i hi
    obtain ⟨h0, h1⟩ := ht
    obtain ⟨hu0, hu1⟩ := hu i hi
    obtain ⟨hv0, hv1⟩ := hv i hi
    constructor <;> nlinarith
  have h := b10_line X c hC₀ u (fun j => v j - u j)
    (fun t ht => hpos _ (hLc t ht)) (fun t ht => hrow _ (hLc t ht))
  have hL0 : (fun j => u j + (0 : ℝ) * (v j - u j)) = u := by funext j; ring
  have hL1 : (fun j => u j + (1 : ℝ) * (v j - u j)) = v := by funext j; ring
  rw [hL0, hL1] at h
  exact h

end b10_taylor

/-! ## §2. Cube, box, `vmap`, `sFun` and `maR` helpers -/

section b10_basic

variable {ι : Type} [DecidableEq ι]

/-- Updating one coordinate into `[0, 1]` stays in `cube X` (`SCScoresDefs.lean:88`). -/
theorem b10_update_mem_cube {X : Finset ι} {u : ι → ℝ} (hu : u ∈ cube X) (j : ι)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : Function.update u j s ∈ cube X := by
  intro i hi
  by_cases hij : i = j
  · subst hij; simp [hs0, hs1]
  · simpa [Function.update_of_ne hij] using hu i hi

/-- `vmap u h` stays in `cube X` (`proof/scores.md:22`). -/
theorem b10_vmap_mem_cube {X : Finset ι} {u : ι → ℝ} (hu : u ∈ cube X) {h : ι → ℝ × ℝ}
    (hh : h ∈ hbox X) : vmap u h ∈ cube X := by
  intro i hi
  obtain ⟨hu0, hu1⟩ := hu i hi
  obtain ⟨h1, h2, h3, h4⟩ := (hh i).1 hi
  unfold vmap
  have e1 : 0 ≤ (1 - u i) * (h i).1 := mul_nonneg (sub_nonneg.2 hu1) h1
  have e2 : 0 ≤ u i * (1 - (h i).2) := mul_nonneg hu0 (sub_nonneg.2 h4)
  have e3 : 0 ≤ u i * (h i).2 := mul_nonneg hu0 h3
  have e4 : 0 ≤ (1 - u i) * (1 - (h i).1) := mul_nonneg (sub_nonneg.2 hu1) (sub_nonneg.2 h2)
  constructor <;> nlinarith

/-- Convexity of `hbox X` along segments (`SCScoresDefs.lean:123`). -/
theorem b10_hbox_seg_mem {X : Finset ι} {h h' : ι → ℝ × ℝ} (hh : h ∈ hbox X) (hh' : h' ∈ hbox X)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (fun i => ((h i).1 + t * ((h' i).1 - (h i).1), (h i).2 + t * ((h' i).2 - (h i).2))) ∈
      hbox X := by
  intro i
  constructor
  · intro hi
    obtain ⟨a1, a2, a3, a4⟩ := (hh i).1 hi
    obtain ⟨b1, b2, b3, b4⟩ := (hh' i).1 hi
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
  · intro hi
    have h0 := (hh i).2 hi
    have h0' := (hh' i).2 hi
    simp [h0, h0']

/-- For `w ∈ [0, 1]` and arbitrary `a, b ∈ ℝ`, `((1 − w)a − wb)² ≤ a² + b²` (`paper/parts/scores.tex:59`). -/
theorem b10_sq_dv_le {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (a b : ℝ) :
    ((1 - w) * a - w * b) ^ 2 ≤ a ^ 2 + b ^ 2 := by
  have h1 : 0 ≤ (w * a + (1 - w) * b) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ 2 * w * (1 - w) * (a ^ 2 + b ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hw0) (sub_nonneg.2 hw1))
      (add_nonneg (sq_nonneg a) (sq_nonneg b))
  nlinarith

/-- `sSup` of `sObj` equals its value at any maximizer (`SCScoresDefs.lean:136`). -/
theorem b10_sSup_eq_of_isSMax {X : Finset ι} {c : Finset ι → ℝ} {A ρ : ℝ} {u : ι → ℝ}
    {h : ι → ℝ × ℝ} (hh : IsSMax X c A ρ u h) :
    sSup (sObj X c A ρ u '' hbox X) = sObj X c A ρ u h := by
  have hub : ∀ y ∈ sObj X c A ρ u '' hbox X, y ≤ sObj X c A ρ u h := by
    rintro _ ⟨k, hk, rfl⟩
    exact hh.2 k hk
  exact le_antisymm (csSup_le ⟨_, ⟨h, hh.1, rfl⟩⟩ hub) (le_csSup ⟨_, hub⟩ ⟨h, hh.1, rfl⟩)

/-- `sFun` equals the sum of the two maximized objectives (`SCScoresDefs.lean:132`). -/
theorem b10_sFun_eq {X : Finset ι} {c : Finset ι → ℝ} {A : ℝ} {u : ι → ℝ}
    {hp hm : ι → ℝ × ℝ} (hhp : IsSMax X c A 1 u hp) (hhm : IsSMax X c A (-1) u hm) :
    sFun X c A u = sObj X c A 1 u hp + sObj X c A (-1) u hm := by
  unfold sFun
  rw [b10_sSup_eq_of_isSMax hhp, b10_sSup_eq_of_isSMax hhm]

/-- Uniform bound on off-diagonal Hessian column norms under `MABounds` (`proof/scores.md:17`). -/
theorem b10_sqrt_maH_le {X : Finset ι} {c : Finset ι → ℝ} {C₀ : ℝ} (hB : MABounds X c C₀)
    {w : ι → ℝ} (hw : w ∈ cube X) {j : ι} (hj : j ∈ X) :
    Real.sqrt (∑ i ∈ X.erase j, maH X c w i j ^ 2) ≤ C₀ := by
  calc Real.sqrt (∑ i ∈ X.erase j, maH X c w i j ^ 2)
      ≤ ∑ i ∈ X.erase j, |maH X c w i j| := by
        rw [Real.sqrt_le_left (Finset.sum_nonneg fun i _ => abs_nonneg _)]
        calc ∑ i ∈ X.erase j, maH X c w i j ^ 2
            = ∑ i ∈ X.erase j, |maH X c w i j| ^ 2 :=
              Finset.sum_congr rfl fun i _ => (sq_abs _).symm
          _ ≤ (∑ i ∈ X.erase j, |maH X c w i j|) ^ 2 :=
              Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => abs_nonneg _
    _ = ∑ i ∈ X.erase j, |maH X c w j i| :=
        Finset.sum_congr rfl fun i _ => by rw [b10_maH_symm]
    _ ≤ ∑ i ∈ X, |maH X c w j i| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset j X)
          (fun _ _ _ => abs_nonneg _)
    _ ≤ C₀ := hB.2.2 w hw j hj

/-- `r_j ≤ C₀` under `MABounds` (`proof/scores.md:34`). -/
theorem b10_maR_le {X : Finset ι} {c : Finset ι → ℝ} {C₀ : ℝ} (hB : MABounds X c C₀)
    {u : ι → ℝ} (hu : u ∈ cube X) {j : ι} (hj : j ∈ X) : maR X c j ≤ C₀ := by
  unfold maR
  refine csSup_le (Set.Nonempty.image _ ⟨u, hu⟩) ?_
  rintro _ ⟨w, hw, rfl⟩
  exact b10_sqrt_maH_le hB hw hj

/-- Off-diagonal column `ℓ²`-norm is bounded by `r_j`, and `0 ≤ r_j` (`proof/scores.md:17`). -/
theorem b10_sum_maH_sq_le_maR_sq {X : Finset ι} {c : Finset ι → ℝ} {C₀ : ℝ} (hB : MABounds X c C₀)
    {w : ι → ℝ} (hw : w ∈ cube X) {j : ι} (hj : j ∈ X) :
    0 ≤ maR X c j ∧ ∑ i ∈ X.erase j, maH X c w i j ^ 2 ≤ maR X c j ^ 2 := by
  have hbdd : BddAbove ((fun v => Real.sqrt (∑ i ∈ X.erase j, maH X c v i j ^ 2)) '' cube X) := by
    refine ⟨C₀, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact b10_sqrt_maH_le hB hv hj
  have hle : Real.sqrt (∑ i ∈ X.erase j, maH X c w i j ^ 2) ≤ maR X c j :=
    le_csSup hbdd ⟨w, hw, rfl⟩
  have hnn : 0 ≤ ∑ i ∈ X.erase j, maH X c w i j ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hR0 : 0 ≤ maR X c j := (Real.sqrt_nonneg _).trans hle
  refine ⟨hR0, ?_⟩
  calc ∑ i ∈ X.erase j, maH X c w i j ^ 2
      = Real.sqrt (∑ i ∈ X.erase j, maH X c w i j ^ 2) ^ 2 := (Real.sq_sqrt hnn).symm
    _ ≤ maR X c j ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2

/-- Cauchy–Schwarz on `Finset`: `(Σ a_i b_i)² ≤ (Σ a_i²)(Σ b_i²)`. -/
theorem b10_cs (X : Finset ι) (a b : ι → ℝ) :
    (∑ i ∈ X, a i * b i) ^ 2 ≤ (∑ i ∈ X, a i ^ 2) * (∑ i ∈ X, b i ^ 2) := by
  have h1 : |∑ i ∈ X, a i * b i| ≤ ∑ i ∈ X, |a i * b i| := Finset.abs_sum_le_sum_abs _ _
  have h2 : (∑ i ∈ X, |a i * b i|) ^ 2 ≤ (∑ i ∈ X, a i ^ 2) * (∑ i ∈ X, b i ^ 2) := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul X (fun i _ => sq_nonneg _)
      (fun i _ => sq_nonneg _) (fun i _ => ?_)
    rw [sq_abs, mul_pow]
  calc (∑ i ∈ X, a i * b i) ^ 2 = |∑ i ∈ X, a i * b i| ^ 2 := (sq_abs _).symm
    _ ≤ (∑ i ∈ X, |a i * b i|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ ≤ _ := h2

end b10_basic

/-! ## §3. Single-coordinate shift identities and bounds -/

section b10_shift

variable {ι : Type} [DecidableEq ι]

/-- Multiaffine expansion of `∂_A F` in a coordinate `j ∉ A` (`SCScoresDefs.lean:365`). -/
theorem b10_maDer_update_not_mem (X : Finset ι) (c : Finset ι → ℝ) (A : Finset ι)
    (ξ : ι → ℝ) {j : ι} (hjA : j ∉ A) (t : ℝ) :
    maDer X c A (Function.update ξ j t) =
      maDer X c A ξ + (t - ξ j) * maDer X c (insert j A) ξ := by
  let f : ℝ → ℝ := fun r => maDer X c A (Function.update ξ j r) - r * maDer X c (insert j A) ξ
  have hf : ∀ r : ℝ, HasDerivAt f 0 r := by
    intro r
    have h := (SCScores.hasDerivAt_maDer X c A ξ hjA r).sub
      ((hasDerivAt_id' r).mul_const (maDer X c (insert j A) ξ))
    exact h.congr_deriv (by ring)
  have hfeq : f t = f (ξ j) := by
    rcases lt_trichotomy t (ξ j) with hlt | heq | hgt
    · obtain ⟨r, -, hr⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hlt
        (fun x _ => (hf x).continuousAt.continuousWithinAt) (fun x _ => hf x)
      have hne : ξ j - t ≠ 0 := sub_ne_zero.2 hlt.ne'
      have h0 : f (ξ j) - f t = 0 := (div_eq_zero_iff.1 hr.symm).resolve_right hne
      linarith
    · rw [heq]
    · obtain ⟨r, -, hr⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hgt
        (fun x _ => (hf x).continuousAt.continuousWithinAt) (fun x _ => hf x)
      have hne : t - ξ j ≠ 0 := sub_ne_zero.2 hgt.ne'
      have h0 : f t - f (ξ j) = 0 := (div_eq_zero_iff.1 hr.symm).resolve_right hne
      linarith
  simp only [f, Function.update_eq_self] at hfeq
  linarith

/-- `∂_j F` does not depend on coordinate `j` (`SCScoresDefs.lean:66`). -/
theorem b10_maDer_update_singleton (X : Finset ι) (c : Finset ι → ℝ) (ξ : ι → ℝ) (j : ι) (t : ℝ) :
    maDer X c {j} (Function.update ξ j t) = maDer X c {j} ξ := by
  unfold maDer
  refine Finset.sum_congr rfl fun D _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun k hk => ?_
  have hkj : k ≠ j := fun h => (Finset.mem_sdiff.1 hk).2 (Finset.mem_singleton.2 h)
  exact Function.update_of_ne hkj t ξ

/-- Exact multiaffine ratio `F(ξ') = F(ξ)(1 + b z_j(ξ))` (`proof/scores.md:49`). -/
theorem b10_shift_eval {X : Finset ι} {c : Finset ι → ℝ} {C₀ : ℝ} (hB : MABounds X c C₀)
    {ξ : ι → ℝ} (hξ : ξ ∈ cube X) (j : ι) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    maEval X c (Function.update ξ j t) = maEval X c ξ * (1 + (t - ξ j) * maZ X c ξ j) ∧
      0 < 1 + (t - ξ j) * maZ X c ξ j := by
  have hξ' : Function.update ξ j t ∈ cube X := b10_update_mem_cube hξ j ht0 ht1
  have hF0 : 0 < maEval X c ξ := hB.1 ξ hξ
  have hF1 : 0 < maEval X c (Function.update ξ j t) := hB.1 _ hξ'
  have hlin := b10_maDer_update_not_mem X c ∅ ξ (Finset.notMem_empty j) t
  simp only [maDer_empty, Finset.insert_empty] at hlin
  have hmul : maEval X c (Function.update ξ j t) =
      maEval X c ξ * (1 + (t - ξ j) * maZ X c ξ j) := by
    rw [hlin]
    unfold maZ maT
    have hne : maEval X c ξ ≠ 0 := hF0.ne'
    field_simp
  refine ⟨hmul, ?_⟩
  have hpos : 0 < maEval X c ξ * (1 + (t - ξ j) * maZ X c ξ j) := hmul ▸ hF1
  exact pos_of_mul_pos_right hpos hF0.le

/-- Denominator lower bound `e^{-C₀} ≤ 1 + b z_j(ξ)` by MVT (`proof/scores.md:52`). -/
theorem b10_shift_denom_lb {X : Finset ι} {c : Finset ι → ℝ} {C₀ : ℝ} (hB : MABounds X c C₀)
    {ξ : ι → ℝ} (hξ : ξ ∈ cube X) {j : ι} (hj : j ∈ X) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp (-C₀) ≤ 1 + (t - ξ j) * maZ X c ξ j := by
  set b : ℝ := t - ξ j
  have hξj := hξ j hj
  have hb_abs : |b| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  let w : ℝ → ι → ℝ := fun τ => Function.update ξ j (ξ j + τ * b)
  have hw_cube : ∀ τ ∈ Set.Icc (0 : ℝ) 1, w τ ∈ cube X := by
    intro τ hτ
    refine b10_update_mem_cube hξ j ?_ ?_
    · change 0 ≤ ξ j + τ * (t - ξ j)
      nlinarith [hτ.1, hτ.2, hξj.1, hξj.2]
    · change ξ j + τ * (t - ξ j) ≤ 1
      nlinarith [hτ.1, hτ.2, hξj.1, hξj.2]
  have hg : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s => Real.log (maEval X c (w s))) (b * maZ X c (w τ) j) τ := by
    intro τ hτ
    have hq : HasDerivAt (fun s => ξ j + s * b) b τ := by
      simpa using ((hasDerivAt_id τ).mul_const b).const_add (ξ j)
    have hF : HasDerivAt (fun r => maEval X c (Function.update ξ j r)) (maDer X c {j} ξ)
        (ξ j + τ * b) := by
      have h := SCScores.hasDerivAt_maDer X c ∅ ξ (Finset.notMem_empty j) (ξ j + τ * b)
      simpa [maDer_empty, Finset.insert_empty] using h
    have hcomp : HasDerivAt (fun s => maEval X c (w s)) (maDer X c {j} ξ * b) τ :=
      show HasDerivAt ((fun r => maEval X c (Function.update ξ j r)) ∘ (fun s => ξ j + s * b))
        (maDer X c {j} ξ * b) τ from hF.comp τ hq
    have hne : maEval X c (w τ) ≠ 0 := (hB.1 _ (hw_cube τ hτ)).ne'
    refine (hcomp.log hne).congr_deriv ?_
    have hd : maDer X c {j} (w τ) = maDer X c {j} ξ := b10_maDer_update_singleton X c ξ j _
    unfold maZ maT
    rw [hd]
    ring
  obtain ⟨τ, hτ, hτeq⟩ := exists_hasDerivAt_eq_slope
    (fun s => Real.log (maEval X c (w s))) (fun s => b * maZ X c (w s) j) zero_lt_one
    (fun s hs => (hg s hs).continuousAt.continuousWithinAt)
    (fun s hs => hg s (Set.Ioo_subset_Icc_self hs))
  have hw0 : w 0 = ξ := by simp [w]
  have hw1 : w 1 = Function.update ξ j t := by simp [w, b]
  rw [sub_zero, div_one, hw0, hw1] at hτeq
  have hz_le : |maZ X c (w τ) j| ≤ C₀ := hB.2.1 _ (hw_cube τ (Set.Ioo_subset_Icc_self hτ)) j hj
  have hlog_abs : |Real.log (maEval X c (Function.update ξ j t)) - Real.log (maEval X c ξ)| ≤ C₀ := by
    rw [← hτeq, abs_mul]
    calc |b| * |maZ X c (w τ) j| ≤ 1 * C₀ :=
          mul_le_mul hb_abs hz_le (abs_nonneg _) zero_le_one
      _ = C₀ := one_mul C₀
  have hlog_ge : -C₀ ≤ Real.log (maEval X c (Function.update ξ j t)) - Real.log (maEval X c ξ) :=
    (abs_le.1 hlog_abs).1
  obtain ⟨heval, hDpos⟩ := b10_shift_eval hB hξ j ht0 ht1
  have hF0 : 0 < maEval X c ξ := hB.1 ξ hξ
  have hlogD : Real.log (maEval X c (Function.update ξ j t)) - Real.log (maEval X c ξ) =
      Real.log (1 + b * maZ X c ξ j) := by
    rw [heval, Real.log_mul hF0.ne' hDpos.ne']
    ring
  rw [hlogD] at hlog_ge
  have hexp := Real.exp_le_exp.2 hlog_ge
  rwa [Real.exp_log hDpos] at hexp

/-- Scalar log bound `|log y| ≤ e^{C₀} |y − 1|` for `y ≥ e^{-C₀}` (`paper/parts/scores.tex:93`). -/
theorem b10_abs_log_le {C₀ y : ℝ} (hC₀ : 0 ≤ C₀) (hy : Real.exp (-C₀) ≤ y) :
    |Real.log y| ≤ Real.exp C₀ * |y - 1| := by
  have hypos : 0 < y := lt_of_lt_of_le (Real.exp_pos _) hy
  have h1le : 1 ≤ Real.exp C₀ := Real.one_le_exp hC₀
  have hinv : y⁻¹ ≤ Real.exp C₀ := by
    have := inv_anti₀ (Real.exp_pos (-C₀)) hy
    rwa [Real.exp_neg, inv_inv] at this
  refine abs_le.2 ⟨?_, ?_⟩
  · have h := Real.log_le_sub_one_of_pos (inv_pos.2 hypos)
    rw [Real.log_inv] at h
    have hsub : y⁻¹ - 1 = (1 - y) * y⁻¹ := by field_simp
    have hle : (1 - y) * y⁻¹ ≤ |y - 1| * Real.exp C₀ := by
      have h1y : 1 - y ≤ |y - 1| := by
        rw [← neg_sub]
        exact neg_le_abs (y - 1)
      calc (1 - y) * y⁻¹ ≤ |y - 1| * y⁻¹ :=
            mul_le_mul_of_nonneg_right h1y (inv_nonneg.2 hypos.le)
        _ ≤ |y - 1| * Real.exp C₀ := mul_le_mul_of_nonneg_left hinv (abs_nonneg _)
    linarith
  · have h := Real.log_le_sub_one_of_pos hypos
    have hle : y - 1 ≤ Real.exp C₀ * |y - 1| := by
      calc y - 1 ≤ |y - 1| := le_abs_self _
        _ = 1 * |y - 1| := (one_mul _).symm
        _ ≤ Real.exp C₀ * |y - 1| := mul_le_mul_of_nonneg_right h1le (abs_nonneg _)
    linarith

/-- Log-change bound `|f(ξ') − f(ξ)| ≤ e^{C₀} |z_j(ξ)|` (`paper/parts/scores.tex:93`). -/
theorem b10_shift_log_bound {X : Finset ι} {c : Finset ι → ℝ} {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hB : MABounds X c C₀) {ξ : ι → ℝ} (hξ : ξ ∈ cube X) {j : ι} (hj : j ∈ X)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |Real.log (maEval X c (Function.update ξ j t)) - Real.log (maEval X c ξ)| ≤
      Real.exp C₀ * |maZ X c ξ j| := by
  obtain ⟨heval, hDpos⟩ := b10_shift_eval hB hξ j ht0 ht1
  have hDlb := b10_shift_denom_lb hB hξ hj ht0 ht1
  have hF0 : 0 < maEval X c ξ := hB.1 ξ hξ
  have hlog : Real.log (maEval X c (Function.update ξ j t)) - Real.log (maEval X c ξ) =
      Real.log (1 + (t - ξ j) * maZ X c ξ j) := by
    rw [heval, Real.log_mul hF0.ne' hDpos.ne']
    ring
  rw [hlog]
  have h1 := b10_abs_log_le hC₀ hDlb
  have hb : |t - ξ j| ≤ 1 := abs_le.2 ⟨by linarith [(hξ j hj).1, (hξ j hj).2],
    by linarith [(hξ j hj).1, (hξ j hj).2]⟩
  have h2 : |(1 + (t - ξ j) * maZ X c ξ j) - 1| ≤ |maZ X c ξ j| := by
    rw [add_sub_cancel_left, abs_mul]
    calc |t - ξ j| * |maZ X c ξ j| ≤ 1 * |maZ X c ξ j| :=
          mul_le_mul_of_nonneg_right hb (abs_nonneg _)
      _ = |maZ X c ξ j| := one_mul _
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos C₀).le)

/-- Exact shift identity `z_i(ξ') − z_i(ξ) = b (H₂)_{ij}(ξ) / (1 + b z_j(ξ))` (`proof/scores.md:49`). -/
theorem b10_shift_z_eq {X : Finset ι} {c : Finset ι → ℝ} {C₀ : ℝ} (hB : MABounds X c C₀)
    {ξ : ι → ℝ} (hξ : ξ ∈ cube X) (j : ι) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    maZ X c (Function.update ξ j t) j = maZ X c ξ j / (1 + (t - ξ j) * maZ X c ξ j) ∧
      ∀ i : ι, maZ X c (Function.update ξ j t) i - maZ X c ξ i =
        (t - ξ j) * maH X c ξ i j / (1 + (t - ξ j) * maZ X c ξ j) := by
  obtain ⟨heval, hDpos⟩ := b10_shift_eval hB hξ j ht0 ht1
  have hF0 : maEval X c ξ ≠ 0 := (hB.1 ξ hξ).ne'
  have hDne : 1 + (t - ξ j) * maZ X c ξ j ≠ 0 := hDpos.ne'
  have hzj : maZ X c (Function.update ξ j t) j =
      maZ X c ξ j / (1 + (t - ξ j) * maZ X c ξ j) := by
    change maDer X c {j} (Function.update ξ j t) / maEval X c (Function.update ξ j t) =
      maDer X c {j} ξ / maEval X c ξ / (1 + (t - ξ j) * maZ X c ξ j)
    rw [b10_maDer_update_singleton, heval, div_div]
  refine ⟨hzj, fun i => ?_⟩
  by_cases hij : i = j
  · subst hij
    rw [hzj]
    simp only [maH, if_true]
    rw [eq_div_iff hDne, sub_mul, div_mul_cancel₀ _ hDne]
    ring
  · have hji : j ∉ ({i} : Finset ι) := by
      simp [Ne.symm hij]
    have hder := b10_maDer_update_not_mem X c {i} ξ hji t
    have hpair : insert j ({i} : Finset ι) = {i, j} := Finset.pair_comm j i
    rw [hpair] at hder
    have hzi : maZ X c (Function.update ξ j t) i =
        (maZ X c ξ i + (t - ξ j) * maT X c {i, j} ξ) / (1 + (t - ξ j) * maZ X c ξ j) := by
      change maDer X c {i} (Function.update ξ j t) / maEval X c (Function.update ξ j t) =
        (maDer X c {i} ξ / maEval X c ξ + (t - ξ j) * (maDer X c {i, j} ξ / maEval X c ξ)) /
          (1 + (t - ξ j) * maZ X c ξ j)
      rw [hder, heval, ← div_div, add_div, mul_div_assoc]
    rw [hzi]
    simp only [maH, if_neg hij]
    rw [eq_div_iff hDne, sub_mul, div_mul_cancel₀ _ hDne]
    ring

/-- Score shift bounds under a single-coordinate move (`proof/scores.md:52`). -/
theorem b10_shift_z_bounds {X : Finset ι} {c : Finset ι → ℝ} {C₀ : ℝ} (hB : MABounds X c C₀)
    {ξ : ι → ℝ} (hξ : ξ ∈ cube X) {j : ι} (hj : j ∈ X) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |maZ X c (Function.update ξ j t) j| ≤ Real.exp C₀ * |maZ X c ξ j| ∧
      |maZ X c (Function.update ξ j t) j - maZ X c ξ j| ≤ Real.exp C₀ * maZ X c ξ j ^ 2 ∧
      ∑ i ∈ X.erase j, (maZ X c (Function.update ξ j t) i - maZ X c ξ i) ^ 2 ≤
        Real.exp (2 * C₀) * maR X c j ^ 2 := by
  obtain ⟨hzj, hzi⟩ := b10_shift_z_eq hB hξ j ht0 ht1
  have hDlb := b10_shift_denom_lb hB hξ hj ht0 ht1
  have hDpos : 0 < 1 + (t - ξ j) * maZ X c ξ j := lt_of_lt_of_le (Real.exp_pos _) hDlb
  have hinv : (1 + (t - ξ j) * maZ X c ξ j)⁻¹ ≤ Real.exp C₀ := by
    have := inv_anti₀ (Real.exp_pos (-C₀)) hDlb
    rwa [Real.exp_neg, inv_inv] at this
  have hb : |t - ξ j| ≤ 1 := abs_le.2 ⟨by linarith [(hξ j hj).1, (hξ j hj).2],
    by linarith [(hξ j hj).1, (hξ j hj).2]⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [hzj, abs_div, abs_of_pos hDpos, div_eq_mul_inv]
    calc |maZ X c ξ j| * (1 + (t - ξ j) * maZ X c ξ j)⁻¹
        ≤ |maZ X c ξ j| * Real.exp C₀ := mul_le_mul_of_nonneg_left hinv (abs_nonneg _)
      _ = Real.exp C₀ * |maZ X c ξ j| := mul_comm _ _
  · rw [hzi j]
    simp only [maH, if_true]
    rw [abs_div, abs_of_pos hDpos, abs_mul, abs_neg,
      abs_of_nonneg (sq_nonneg (maZ X c ξ j)), div_eq_mul_inv]
    calc |t - ξ j| * maZ X c ξ j ^ 2 * (1 + (t - ξ j) * maZ X c ξ j)⁻¹
        ≤ 1 * maZ X c ξ j ^ 2 * Real.exp C₀ := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hb (sq_nonneg _)) hinv
            (inv_nonneg.2 hDpos.le) (by positivity)
      _ = Real.exp C₀ * maZ X c ξ j ^ 2 := by ring
  · have hR := (b10_sum_maH_sq_le_maR_sq hB hξ hj).2
    have hb2 : (t - ξ j) ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hb 2
      rwa [sq_abs, one_pow] at this
    have hinv2 : ((1 + (t - ξ j) * maZ X c ξ j)⁻¹) ^ 2 ≤ Real.exp (2 * C₀) := by
      have := pow_le_pow_left₀ (inv_nonneg.2 hDpos.le) hinv 2
      rwa [← Real.exp_nat_mul, Nat.cast_ofNat] at this
    have hsum : ∑ i ∈ X.erase j, (maZ X c (Function.update ξ j t) i - maZ X c ξ i) ^ 2 =
        ((t - ξ j) ^ 2 * ((1 + (t - ξ j) * maZ X c ξ j)⁻¹) ^ 2) *
          ∑ i ∈ X.erase j, maH X c ξ i j ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hzi i, div_eq_mul_inv]
      ring
    rw [hsum]
    have hcoeff : (t - ξ j) ^ 2 * ((1 + (t - ξ j) * maZ X c ξ j)⁻¹) ^ 2 ≤ Real.exp (2 * C₀) := by
      calc (t - ξ j) ^ 2 * ((1 + (t - ξ j) * maZ X c ξ j)⁻¹) ^ 2
          ≤ 1 * Real.exp (2 * C₀) := mul_le_mul hb2 hinv2 (sq_nonneg _) zero_le_one
        _ = Real.exp (2 * C₀) := one_mul _
    exact mul_le_mul hcoeff hR (Finset.sum_nonneg fun i _ => sq_nonneg _) (Real.exp_pos _).le

end b10_shift

/-! ## §4. First-order optimality, strong concavity, and optimizer stability -/

section b10_opt

variable {ι : Type} [DecidableEq ι]

/-- Nonpositivity of the right derivative at a maximum on `[0, 1]` (`paper/parts/scores.tex:103`). -/
theorem b10_deriv_nonpos_of_max {g : ℝ → ℝ} {d : ℝ} (hg : HasDerivAt g d 0)
    (hmax : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ≤ g 0) : d ≤ 0 := by
  refine le_of_tendsto hg.tendsto_slope_zero_right ?_
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨1, zero_lt_one, fun t ht hpos => ?_⟩
  simp only [Real.dist_eq, sub_zero, Set.mem_Ioi] at ht hpos
  have ht1 : t ≤ 1 := by linarith [(abs_lt.mp ht).2]
  have hle : g (0 + t) - g 0 ≤ 0 := by
    rw [zero_add]
    linarith [hmax t ⟨hpos.le, ht1⟩]
  rw [smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hpos.le) hle

/-- Directional `h`-gradient pairing `⟨∇_h G_ρ(w, k), δ⟩` (`paper/parts/scores.tex:98`). -/
def b10_gradPair (X : Finset ι) (c : Finset ι → ℝ) (A ρ : ℝ) (w : ι → ℝ)
    (k δ : ι → ℝ × ℝ) : ℝ :=
  ∑ i ∈ X, ((ρ * (1 - w i) * maZ X c (vmap w k) i - A * (k i).1) * (δ i).1 +
    (-(ρ * w i * maZ X c (vmap w k) i) - A * (k i).2) * (δ i).2)

/-- First-order variational inequality on `hbox X` (`paper/parts/scores.tex:103`). -/
theorem b10_foc {X : Finset ι} {c : Finset ι → ℝ} {C₀ A ρ : ℝ} (hB : MABounds X c C₀)
    {w : ι → ℝ} (hw : w ∈ cube X) {k k' : ι → ℝ × ℝ} (hk : IsSMax X c A ρ w k)
    (hk' : k' ∈ hbox X) :
    b10_gradPair X c A ρ w k (fun i => ((k' i).1 - (k i).1, (k' i).2 - (k i).2)) ≤ 0 := by
  let δ : ι → ℝ × ℝ := fun i => ((k' i).1 - (k i).1, (k' i).2 - (k i).2)
  let kt : ℝ → ι → ℝ × ℝ := fun t i => ((k i).1 + t * (δ i).1, (k i).2 + t * (δ i).2)
  let dv : ι → ℝ := fun i => (1 - w i) * (δ i).1 - w i * (δ i).2
  have hv_eq : ∀ t : ℝ, vmap w (kt t) = fun i => vmap w k i + t * dv i := by
    intro t
    funext i
    unfold vmap
    simp only [kt, dv]
    ring
  have hv0 : vmap w k ∈ cube X := b10_vmap_mem_cube hw hk.1
  have hP0 : maEval X c (fun i => vmap w k i + (0 : ℝ) * dv i) ≠ 0 := by
    have : (fun i => vmap w k i + (0 : ℝ) * dv i) = vmap w k := by funext i; ring
    rw [this]
    exact (hB.1 _ hv0).ne'
  have hlog : HasDerivAt (fun t => Real.log (maEval X c (vmap w (kt t))))
      (∑ i ∈ X, maZ X c (vmap w k) i * dv i) 0 := by
    have h := b10_hasDerivAt_log X c (vmap w k) dv 0 hP0
    have h0 : (fun i => vmap w k i + (0 : ℝ) * dv i) = vmap w k := by funext i; ring
    rw [h0] at h
    convert h using 1
    funext t
    rw [hv_eq t]
  have hquad : HasDerivAt (fun t => ∑ i ∈ X, ((kt t i).1 ^ 2 + (kt t i).2 ^ 2))
      (∑ i ∈ X, (2 * (k i).1 * (δ i).1 + 2 * (k i).2 * (δ i).2)) 0 := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have h1 : HasDerivAt (fun t => (k i).1 + t * (δ i).1) (δ i).1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (δ i).1).const_add (k i).1
    have h2 : HasDerivAt (fun t => (k i).2 + t * (δ i).2) (δ i).2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (δ i).2).const_add (k i).2
    have hsq1 : HasDerivAt (fun t => ((k i).1 + t * (δ i).1) ^ 2) (2 * (k i).1 * (δ i).1) 0 := by
      simp_rw [sq]
      exact (h1.mul h1).congr_deriv (by ring)
    have hsq2 : HasDerivAt (fun t => ((k i).2 + t * (δ i).2) ^ 2) (2 * (k i).2 * (δ i).2) 0 := by
      simp_rw [sq]
      exact (h2.mul h2).congr_deriv (by ring)
    exact hsq1.add hsq2
  have hg : HasDerivAt (fun t => sObj X c A ρ w (kt t)) (b10_gradPair X c A ρ w k δ) 0 := by
    have h := ((hlog.sub_const (Real.log (maEval X c w))).const_mul ρ).sub
      (hquad.const_mul (A / 2))
    refine h.congr_deriv ?_
    unfold b10_gradPair
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [dv]
    ring
  refine b10_deriv_nonpos_of_max hg fun t ht => ?_
  have hkt0 : kt 0 = k := by
    funext i
    simp [kt]
  rw [hkt0]
  exact hk.2 (kt t) (b10_hbox_seg_mem hk.1 hk' ht.1 ht.2)

/-- Strong concavity upper bound on `hbox X` with modulus `A − C₀ ≥ 1` (`paper/parts/scores.tex:100`). -/
theorem b10_strong_concave (H_ma_taylor : MATaylorStmt) {C₀ A ρ : ℝ} (hC₀ : 0 ≤ C₀)
    (hA : 2 * C₀ + 1 ≤ A) (hρ : ρ = 1 ∨ ρ = -1) [Fintype ι] {X : Finset ι} {c : Finset ι → ℝ}
    (hB : MABounds X c C₀) {w : ι → ℝ} (hw : w ∈ cube X) {k k' : ι → ℝ × ℝ}
    (hk : k ∈ hbox X) (hk' : k' ∈ hbox X) :
    sObj X c A ρ w k' - sObj X c A ρ w k ≤
      b10_gradPair X c A ρ w k (fun i => ((k' i).1 - (k i).1, (k' i).2 - (k i).2)) -
        1 / 2 * ∑ i ∈ X, (((k' i).1 - (k i).1) ^ 2 + ((k' i).2 - (k i).2) ^ 2) := by
  let δ : ι → ℝ × ℝ := fun i => ((k' i).1 - (k i).1, (k' i).2 - (k i).2)
  have hvk : vmap w k ∈ cube X := b10_vmap_mem_cube hw hk
  have hvk' : vmap w k' ∈ cube X := b10_vmap_mem_cube hw hk'
  have htay := (H_ma_taylor C₀ hC₀ X c hB (vmap w k) hvk (vmap w k') hvk').1
  have hρ_bound : ρ * (Real.log (maEval X c (vmap w k')) - Real.log (maEval X c (vmap w k))) ≤
      ρ * ∑ i ∈ X, maZ X c (vmap w k) i * (vmap w k' i - vmap w k i) +
        C₀ / 2 * ∑ i ∈ X, (vmap w k' i - vmap w k i) ^ 2 := by
    have habs := abs_le.1 htay
    rcases hρ with rfl | rfl <;> linarith
  have hdv_sq : ∑ i ∈ X, (vmap w k' i - vmap w k i) ^ 2 ≤
      ∑ i ∈ X, ((δ i).1 ^ 2 + (δ i).2 ^ 2) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have heq : vmap w k' i - vmap w k i = (1 - w i) * (δ i).1 - w i * (δ i).2 := by
      unfold vmap
      simp only [δ]
      ring
    rw [heq]
    exact b10_sq_dv_le (hw i hi).1 (hw i hi).2 (δ i).1 (δ i).2
  have hlin_eq : ρ * ∑ i ∈ X, maZ X c (vmap w k) i * (vmap w k' i - vmap w k i) -
      A / 2 * ∑ i ∈ X, ((k' i).1 ^ 2 + (k' i).2 ^ 2) +
      A / 2 * ∑ i ∈ X, ((k i).1 ^ 2 + (k i).2 ^ 2) =
      b10_gradPair X c A ρ w k δ - A / 2 * ∑ i ∈ X, ((δ i).1 ^ 2 + (δ i).2 ^ 2) := by
    unfold b10_gradPair
    have h1 : A / 2 * ∑ i ∈ X, ((k' i).1 ^ 2 + (k' i).2 ^ 2) -
        A / 2 * ∑ i ∈ X, ((k i).1 ^ 2 + (k i).2 ^ 2) =
        ∑ i ∈ X, (A * (k i).1 * (δ i).1 + A * (k i).2 * (δ i).2) +
          A / 2 * ∑ i ∈ X, ((δ i).1 ^ 2 + (δ i).2 ^ 2) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [δ]
      ring
    have h2 : ρ * ∑ i ∈ X, maZ X c (vmap w k) i * (vmap w k' i - vmap w k i) -
        ∑ i ∈ X, (A * (k i).1 * (δ i).1 + A * (k i).2 * (δ i).2) =
        ∑ i ∈ X, ((ρ * (1 - w i) * maZ X c (vmap w k) i - A * (k i).1) * (δ i).1 +
          (-(ρ * w i * maZ X c (vmap w k) i) - A * (k i).2) * (δ i).2) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold vmap
      simp only [δ]
      ring
    linarith
  have hδnn : 0 ≤ ∑ i ∈ X, ((δ i).1 ^ 2 + (δ i).2 ^ 2) :=
    Finset.sum_nonneg fun i _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hC0dv : C₀ / 2 * ∑ i ∈ X, (vmap w k' i - vmap w k i) ^ 2 ≤
      C₀ / 2 * ∑ i ∈ X, ((δ i).1 ^ 2 + (δ i).2 ^ 2) :=
    mul_le_mul_of_nonneg_left hdv_sq (by linarith)
  have hAC : (1 / 2 : ℝ) * ∑ i ∈ X, ((δ i).1 ^ 2 + (δ i).2 ^ 2) ≤
      (A - C₀) / 2 * ∑ i ∈ X, ((δ i).1 ^ 2 + (δ i).2 ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith) hδnn
  unfold sObj
  linarith

/-- Frozen-optimizer change, optimizer stability `‖h' − h‖ = O(Q_j)` and gain `O(Q_j²)`
(`paper/parts/scores.tex:96-105`). -/
theorem b10_opt_stability (H_ma_taylor : MATaylorStmt) {C₀ A ρ : ℝ} (hC₀ : 0 ≤ C₀)
    (hA : 2 * C₀ + 1 ≤ A) (hρ : ρ = 1 ∨ ρ = -1) [Fintype ι] {X : Finset ι} {c : Finset ι → ℝ}
    (hB : MABounds X c C₀) {u : ι → ℝ} (hu : u ∈ cube X) {j : ι} (hj : j ∈ X)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {h h' : ι → ℝ × ℝ}
    (hh : IsSMax X c A ρ u h) (hh' : IsSMax X c A ρ (Function.update u j s) h') :
    |sObj X c A ρ (Function.update u j s) h - sObj X c A ρ u h| ≤
        Real.exp C₀ * (|maZ X c u j| + |maZ X c (vmap u h) j|) ∧
      0 ≤ sObj X c A ρ (Function.update u j s) h' - sObj X c A ρ (Function.update u j s) h ∧
      sObj X c A ρ (Function.update u j s) h' - sObj X c A ρ (Function.update u j s) h ≤
        2 * (Real.exp C₀ + 1) ^ 2 * (maR X c j + |maZ X c (vmap u h) j|) ^ 2 ∧
      ∑ i ∈ X, (((h' i).1 - (h i).1) ^ 2 + ((h' i).2 - (h i).2) ^ 2) ≤
        8 * (Real.exp C₀ + 1) ^ 2 * (maR X c j + |maZ X c (vmap u h) j|) ^ 2 := by
  set u' : ι → ℝ := Function.update u j s
  have hu' : u' ∈ cube X := b10_update_mem_cube hu j hs0 hs1
  have hv : vmap u h ∈ cube X := b10_vmap_mem_cube hu hh.1
  have hvf : vmap u' h ∈ cube X := b10_vmap_mem_cube hu' hh.1
  have hvf_eq : vmap u' h = Function.update (vmap u h) j (vmap u' h j) := by
    funext i
    by_cases hij : i = j
    · subst hij; simp
    · simp only [Function.update_of_ne hij, vmap, u']
  have hvfj := hvf j hj
  -- Part 1: objective change with frozen `h`.
  have hfrozen : |sObj X c A ρ u' h - sObj X c A ρ u h| ≤
      Real.exp C₀ * (|maZ X c u j| + |maZ X c (vmap u h) j|) := by
    have hdiff : sObj X c A ρ u' h - sObj X c A ρ u h =
        ρ * ((Real.log (maEval X c (vmap u' h)) - Real.log (maEval X c (vmap u h))) -
          (Real.log (maEval X c u') - Real.log (maEval X c u))) := by
      unfold sObj; ring
    rw [hdiff, abs_mul]
    have hρ1 : |ρ| = 1 := by rcases hρ with rfl | rfl <;> norm_num
    rw [hρ1, one_mul]
    have h1 := b10_shift_log_bound hC₀ hB hv hj hvfj.1 hvfj.2
    rw [← hvf_eq] at h1
    have h2 := b10_shift_log_bound hC₀ hB hu hj hs0 hs1
    calc |Real.log (maEval X c (vmap u' h)) - Real.log (maEval X c (vmap u h)) -
            (Real.log (maEval X c u') - Real.log (maEval X c u))|
        ≤ |Real.log (maEval X c (vmap u' h)) - Real.log (maEval X c (vmap u h))| +
            |Real.log (maEval X c u') - Real.log (maEval X c u)| := abs_sub _ _
      _ ≤ Real.exp C₀ * |maZ X c (vmap u h) j| + Real.exp C₀ * |maZ X c u j| := add_le_add h1 h2
      _ = Real.exp C₀ * (|maZ X c u j| + |maZ X c (vmap u h) j|) := by ring
  -- Part 2–4: strong concavity + FOC + gradient difference bound.
  let δ : ι → ℝ × ℝ := fun i => ((h' i).1 - (h i).1, (h' i).2 - (h i).2)
  have hgain0 : 0 ≤ sObj X c A ρ u' h' - sObj X c A ρ u' h := sub_nonneg.2 (hh'.2 h hh.1)
  have hsc := b10_strong_concave H_ma_taylor hC₀ hA hρ hB hu' hh.1 hh'.1
  have hfoc := b10_foc hB hu hh hh'.1
  have hgd : sObj X c A ρ u' h' - sObj X c A ρ u' h ≤
      (b10_gradPair X c A ρ u' h δ - b10_gradPair X c A ρ u h δ) -
        1 / 2 * ∑ i ∈ X, ((δ i).1 ^ 2 + (δ i).2 ^ 2) := by
    linarith
  let g1 : ι → ℝ := fun i => (1 - u' i) * maZ X c (vmap u' h) i - (1 - u i) * maZ X c (vmap u h) i
  let g2 : ι → ℝ := fun i => -(u' i * maZ X c (vmap u' h) i) + u i * maZ X c (vmap u h) i
  have hpair_eq : b10_gradPair X c A ρ u' h δ - b10_gradPair X c A ρ u h δ =
      ∑ i ∈ X, (ρ * g1 i * (δ i).1 + ρ * g2 i * (δ i).2) := by
    unfold b10_gradPair
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [g1, g2]
    ring
  have hρ2 : ρ ^ 2 = 1 := by rcases hρ with rfl | rfl <;> norm_num
  have hamgm : b10_gradPair X c A ρ u' h δ - b10_gradPair X c A ρ u h δ ≤
      ∑ i ∈ X, (g1 i ^ 2 + g2 i ^ 2) + 1 / 4 * ∑ i ∈ X, ((δ i).1 ^ 2 + (δ i).2 ^ 2) := by
    rw [hpair_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have e1 : g1 i ^ 2 + ρ ^ 2 * (δ i).1 ^ 2 / 4 - ρ * g1 i * (δ i).1 =
        (g1 i - ρ * (δ i).1 / 2) ^ 2 := by ring
    have e2 : g2 i ^ 2 + ρ ^ 2 * (δ i).2 ^ 2 / 4 - ρ * g2 i * (δ i).2 =
        (g2 i - ρ * (δ i).2 / 2) ^ 2 := by ring
    rw [hρ2, one_mul] at e1 e2
    linarith [sq_nonneg (g1 i - ρ * (δ i).1 / 2), sq_nonneg (g2 i - ρ * (δ i).2 / 2)]
  -- Bound `∑_{i∈X} (g1 i² + g2 i²)` by splitting `i = j` and `i ∈ X.erase j`.
  obtain ⟨hzj_le, -, hze_le⟩ := b10_shift_z_bounds hB hv hj hvfj.1 hvfj.2
  rw [← hvf_eq] at hzj_le hze_le
  have hgj : g1 j ^ 2 + g2 j ^ 2 ≤ 2 * (Real.exp C₀ + 1) ^ 2 * maZ X c (vmap u h) j ^ 2 := by
    have hu'j := hu' j hj
    have huj := hu j hj
    have hg1 : |g1 j| ≤ (Real.exp C₀ + 1) * |maZ X c (vmap u h) j| := by
      calc |g1 j| ≤ |(1 - u' j) * maZ X c (vmap u' h) j| + |(1 - u j) * maZ X c (vmap u h) j| :=
            abs_sub _ _
        _ = (1 - u' j) * |maZ X c (vmap u' h) j| + (1 - u j) * |maZ X c (vmap u h) j| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hu'j.2),
              abs_of_nonneg (sub_nonneg.2 huj.2)]
        _ ≤ 1 * (Real.exp C₀ * |maZ X c (vmap u h) j|) + 1 * |maZ X c (vmap u h) j| := by
            refine add_le_add ?_ (mul_le_mul_of_nonneg_right (by linarith [huj.1]) (abs_nonneg _))
            exact mul_le_mul (by linarith [hu'j.1]) hzj_le (abs_nonneg _) zero_le_one
        _ = (Real.exp C₀ + 1) * |maZ X c (vmap u h) j| := by ring
    have hg2 : |g2 j| ≤ (Real.exp C₀ + 1) * |maZ X c (vmap u h) j| := by
      have hsub : g2 j = u j * maZ X c (vmap u h) j - u' j * maZ X c (vmap u' h) j := by
        simp only [g2]; ring
      rw [hsub]
      calc |u j * maZ X c (vmap u h) j - u' j * maZ X c (vmap u' h) j|
          ≤ |u j * maZ X c (vmap u h) j| + |u' j * maZ X c (vmap u' h) j| := abs_sub _ _
        _ = u j * |maZ X c (vmap u h) j| + u' j * |maZ X c (vmap u' h) j| := by
            rw [abs_mul, abs_mul, abs_of_nonneg huj.1, abs_of_nonneg hu'j.1]
        _ ≤ 1 * |maZ X c (vmap u h) j| + 1 * (Real.exp C₀ * |maZ X c (vmap u h) j|) := by
            refine add_le_add (mul_le_mul_of_nonneg_right huj.2 (abs_nonneg _)) ?_
            exact mul_le_mul hu'j.2 hzj_le (abs_nonneg _) zero_le_one
        _ = (Real.exp C₀ + 1) * |maZ X c (vmap u h) j| := by ring
    have hsq1 : g1 j ^ 2 ≤ ((Real.exp C₀ + 1) * |maZ X c (vmap u h) j|) ^ 2 := by
      rw [← sq_abs (g1 j)]
      exact pow_le_pow_left₀ (abs_nonneg _) hg1 2
    have hsq2 : g2 j ^ 2 ≤ ((Real.exp C₀ + 1) * |maZ X c (vmap u h) j|) ^ 2 := by
      rw [← sq_abs (g2 j)]
      exact pow_le_pow_left₀ (abs_nonneg _) hg2 2
    have hsqz : ((Real.exp C₀ + 1) * |maZ X c (vmap u h) j|) ^ 2 =
        (Real.exp C₀ + 1) ^ 2 * maZ X c (vmap u h) j ^ 2 := by
      rw [mul_pow, sq_abs]
    linarith
  have hgoff : ∑ i ∈ X.erase j, (g1 i ^ 2 + g2 i ^ 2) ≤ Real.exp (2 * C₀) * maR X c j ^ 2 := by
    refine le_trans (Finset.sum_le_sum fun i hi => ?_) hze_le
    have hij : i ≠ j := (Finset.mem_erase.1 hi).1
    have hiX : i ∈ X := (Finset.mem_erase.1 hi).2
    have hui : u' i = u i := Function.update_of_ne hij s u
    have h1 : g1 i = (1 - u i) * (maZ X c (vmap u' h) i - maZ X c (vmap u h) i) := by
      simp only [g1, hui]; ring
    have h2 : g2 i = -(u i * (maZ X c (vmap u' h) i - maZ X c (vmap u h) i)) := by
      simp only [g2, hui]; ring
    rw [h1, h2]
    have hcoeff : (1 - u i) ^ 2 + u i ^ 2 ≤ 1 := by
      have hprod : 0 ≤ 2 * u i * (1 - u i) :=
        mul_nonneg (mul_nonneg (by norm_num) (hu i hiX).1) (sub_nonneg.2 (hu i hiX).2)
      linarith [show (1 - u i) ^ 2 + u i ^ 2 + 2 * u i * (1 - u i) = 1 by ring]
    have hfactor : ((1 - u i) * (maZ X c (vmap u' h) i - maZ X c (vmap u h) i)) ^ 2 +
        (-(u i * (maZ X c (vmap u' h) i - maZ X c (vmap u h) i))) ^ 2 =
        ((1 - u i) ^ 2 + u i ^ 2) * (maZ X c (vmap u' h) i - maZ X c (vmap u h) i) ^ 2 := by ring
    rw [hfactor]
    calc ((1 - u i) ^ 2 + u i ^ 2) * (maZ X c (vmap u' h) i - maZ X c (vmap u h) i) ^ 2
        ≤ 1 * (maZ X c (vmap u' h) i - maZ X c (vmap u h) i) ^ 2 :=
          mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
      _ = (maZ X c (vmap u' h) i - maZ X c (vmap u h) i) ^ 2 := one_mul _
  have hgsum : ∑ i ∈ X, (g1 i ^ 2 + g2 i ^ 2) ≤
      2 * (Real.exp C₀ + 1) ^ 2 * (maR X c j + |maZ X c (vmap u h) j|) ^ 2 := by
    rw [← Finset.add_sum_erase X (fun i => g1 i ^ 2 + g2 i ^ 2) hj]
    have hR0 : 0 ≤ maR X c j := (b10_sum_maH_sq_le_maR_sq hB hv hj).1
    have hexp2 : Real.exp (2 * C₀) ≤ 2 * (Real.exp C₀ + 1) ^ 2 := by
      have hsq : Real.exp (2 * C₀) = Real.exp C₀ ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [hsq]
      have hpos := Real.exp_pos C₀
      have hdiff : 2 * (Real.exp C₀ + 1) ^ 2 - Real.exp C₀ ^ 2 =
          Real.exp C₀ ^ 2 + 4 * Real.exp C₀ + 2 := by ring
      linarith [sq_nonneg (Real.exp C₀)]
    have hcross : maR X c j ^ 2 + maZ X c (vmap u h) j ^ 2 ≤
        (maR X c j + |maZ X c (vmap u h) j|) ^ 2 := by
      have hprod : 0 ≤ maR X c j * |maZ X c (vmap u h) j| :=
        mul_nonneg hR0 (abs_nonneg (maZ X c (vmap u h) j))
      have hexp : (maR X c j + |maZ X c (vmap u h) j|) ^ 2 =
          maR X c j ^ 2 + 2 * (maR X c j * |maZ X c (vmap u h) j|) +
            |maZ X c (vmap u h) j| ^ 2 := by ring
      rw [hexp, sq_abs]
      linarith
    have hRle : Real.exp (2 * C₀) * maR X c j ^ 2 ≤ 2 * (Real.exp C₀ + 1) ^ 2 * maR X c j ^ 2 :=
      mul_le_mul_of_nonneg_right hexp2 (sq_nonneg _)
    calc g1 j ^ 2 + g2 j ^ 2 + ∑ i ∈ X.erase j, (g1 i ^ 2 + g2 i ^ 2)
        ≤ 2 * (Real.exp C₀ + 1) ^ 2 * maZ X c (vmap u h) j ^ 2 +
            Real.exp (2 * C₀) * maR X c j ^ 2 := add_le_add hgj hgoff
      _ ≤ 2 * (Real.exp C₀ + 1) ^ 2 * maZ X c (vmap u h) j ^ 2 +
            2 * (Real.exp C₀ + 1) ^ 2 * maR X c j ^ 2 := add_le_add le_rfl hRle
      _ = 2 * (Real.exp C₀ + 1) ^ 2 * (maR X c j ^ 2 + maZ X c (vmap u h) j ^ 2) := by ring
      _ ≤ 2 * (Real.exp C₀ + 1) ^ 2 * (maR X c j + |maZ X c (vmap u h) j|) ^ 2 :=
          mul_le_mul_of_nonneg_left hcross (by positivity)
  have hmain : sObj X c A ρ u' h' - sObj X c A ρ u' h ≤
      2 * (Real.exp C₀ + 1) ^ 2 * (maR X c j + |maZ X c (vmap u h) j|) ^ 2 -
        1 / 4 * ∑ i ∈ X, ((δ i).1 ^ 2 + (δ i).2 ^ 2) := by
    linarith
  have hδnn : 0 ≤ ∑ i ∈ X, ((δ i).1 ^ 2 + (δ i).2 ^ 2) :=
    Finset.sum_nonneg fun i _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  exact ⟨hfrozen, hgain0, by linarith, by linarith⟩

end b10_opt

/-! ## §5. Last-move score bound and proof of `B10Stmt` -/

section b10_main

variable {ι : Type} [DecidableEq ι]

/-- Score change along the optimizer move `v_f → v'` is `O(Q_j²)` (`paper/parts/scores.tex:107-111`). -/
theorem b10_last_move_z_j (H_ma_taylor : MATaylorStmt) {C₀ A ρ : ℝ} (hC₀ : 0 ≤ C₀)
    (hA : 2 * C₀ + 1 ≤ A) (hρ : ρ = 1 ∨ ρ = -1) [Fintype ι] {X : Finset ι} {c : Finset ι → ℝ}
    (hB : MABounds X c C₀) {u : ι → ℝ} (hu : u ∈ cube X) {j : ι} (hj : j ∈ X)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {h h' : ι → ℝ × ℝ}
    (hh : IsSMax X c A ρ u h) (hh' : IsSMax X c A ρ (Function.update u j s) h') :
    let q := maR X c j + |maZ X c (vmap u h) j|
    let Kz := C₀ * (3 * C₀ * (Real.exp C₀ + 1) + Real.exp C₀)
    |maZ X c (vmap (Function.update u j s) h') j| ≤
        (3 * C₀ * (Real.exp C₀ + 1) + Real.exp C₀) * q ∧
      |maZ X c (vmap (Function.update u j s) h') j - maZ X c (vmap (Function.update u j s) h) j| ≤
        3 * (Real.exp C₀ + 1) * (Kz + 1) * q ^ 2 := by
  intro q Kz
  set u' : ι → ℝ := Function.update u j s
  set vf : ι → ℝ := vmap u' h
  set v' : ι → ℝ := vmap u' h'
  have hu' : u' ∈ cube X := b10_update_mem_cube hu j hs0 hs1
  have hv : vmap u h ∈ cube X := b10_vmap_mem_cube hu hh.1
  have hvf : vf ∈ cube X := b10_vmap_mem_cube hu' hh.1
  have hv' : v' ∈ cube X := b10_vmap_mem_cube hu' hh'.1
  have hR0 : 0 ≤ maR X c j := (b10_sum_maH_sq_le_maR_sq hB hv hj).1
  have hq0 : 0 ≤ q := add_nonneg hR0 (abs_nonneg _)
  have hvf_eq : vf = Function.update (vmap u h) j (vf j) := by
    funext i
    by_cases hij : i = j
    · subst hij; simp [vf]
    · simp only [Function.update_of_ne hij, vf, vmap, u']
  have hvfj := hvf j hj
  have hzf_le : |maZ X c vf j| ≤ Real.exp C₀ * q := by
    have h1 := (b10_shift_z_bounds hB hv hj hvfj.1 hvfj.2).1
    rw [← hvf_eq] at h1
    have hle : |maZ X c (vmap u h) j| ≤ q := le_add_of_nonneg_left hR0
    exact h1.trans (mul_le_mul_of_nonneg_left hle (Real.exp_pos C₀).le)
  have hδ_le := (b10_opt_stability H_ma_taylor hC₀ hA hρ hB hu hj hs0 hs1 hh hh').2.2.2
  -- Bound `‖v' − v_f‖² ≤ 9(e^{C₀}+1)² q²`.
  have hdv_sq : ∑ i ∈ X, (v' i - vf i) ^ 2 ≤ (3 * (Real.exp C₀ + 1) * q) ^ 2 := by
    have h1 : ∑ i ∈ X, (v' i - vf i) ^ 2 ≤
        ∑ i ∈ X, (((h' i).1 - (h i).1) ^ 2 + ((h' i).2 - (h i).2) ^ 2) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have heq : v' i - vf i =
          (1 - u' i) * ((h' i).1 - (h i).1) - u' i * ((h' i).2 - (h i).2) := by
        simp only [v', vf, vmap]; ring
      rw [heq]
      exact b10_sq_dv_le (hu' i hi).1 (hu' i hi).2 _ _
    have h89 : 8 * (Real.exp C₀ + 1) ^ 2 * q ^ 2 ≤ (3 * (Real.exp C₀ + 1) * q) ^ 2 := by
      have : 0 ≤ (Real.exp C₀ + 1) ^ 2 * q ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
      nlinarith
    exact (h1.trans hδ_le).trans h89
  -- Segment `w(τ) = v_f + τ(v' − v_f)` stays in `cube X`, and `|z_j(w τ)| ≤ (3 C₀ (e^{C₀}+1) + e^{C₀}) q`.
  let w : ℝ → ι → ℝ := fun τ i => vf i + τ * (v' i - vf i)
  have hw_cube : ∀ τ ∈ Set.Icc (0 : ℝ) 1, w τ ∈ cube X := by
    intro τ hτ i hi
    obtain ⟨a0, a1⟩ := hvf i hi
    obtain ⟨b0, b1⟩ := hv' i hi
    constructor <;> dsimp only [w] <;> nlinarith [hτ.1, hτ.2]
  have hw_z : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      |maZ X c (w τ) j| ≤ (3 * C₀ * (Real.exp C₀ + 1) + Real.exp C₀) * q := by
    intro τ hτ
    have hLip := (H_ma_taylor C₀ hC₀ X c hB vf hvf (w τ) (hw_cube τ hτ)).2
    have hterm : (maZ X c (w τ) j - maZ X c vf j) ^ 2 ≤
        ∑ i ∈ X, (maZ X c (w τ) i - maZ X c vf i) ^ 2 :=
      Finset.single_le_sum (f := fun i => (maZ X c (w τ) i - maZ X c vf i) ^ 2)
        (fun i _ => sq_nonneg _) hj
    have hdist : ∑ i ∈ X, (w τ i - vf i) ^ 2 ≤ (3 * (Real.exp C₀ + 1) * q) ^ 2 := by
      have hτ2 : τ ^ 2 ≤ 1 := by nlinarith [hτ.1, hτ.2]
      have hsum : ∑ i ∈ X, (w τ i - vf i) ^ 2 = τ ^ 2 * ∑ i ∈ X, (v' i - vf i) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [w]; ring
      rw [hsum]
      calc τ ^ 2 * ∑ i ∈ X, (v' i - vf i) ^ 2
          ≤ 1 * (3 * (Real.exp C₀ + 1) * q) ^ 2 :=
            mul_le_mul hτ2 hdv_sq (Finset.sum_nonneg fun i _ => sq_nonneg _) zero_le_one
        _ = (3 * (Real.exp C₀ + 1) * q) ^ 2 := one_mul _
    have hsq : (maZ X c (w τ) j - maZ X c vf j) ^ 2 ≤
        (3 * C₀ * (Real.exp C₀ + 1) * q) ^ 2 := by
      calc (maZ X c (w τ) j - maZ X c vf j) ^ 2
          ≤ C₀ ^ 2 * ∑ i ∈ X, (w τ i - vf i) ^ 2 := hterm.trans hLip
        _ ≤ C₀ ^ 2 * (3 * (Real.exp C₀ + 1) * q) ^ 2 :=
            mul_le_mul_of_nonneg_left hdist (sq_nonneg C₀)
        _ = (3 * C₀ * (Real.exp C₀ + 1) * q) ^ 2 := by ring
    have hdiff : |maZ X c (w τ) j - maZ X c vf j| ≤ 3 * C₀ * (Real.exp C₀ + 1) * q := by
      have hnn : 0 ≤ 3 * C₀ * (Real.exp C₀ + 1) * q := by
        have := Real.exp_pos C₀
        positivity
      have := sq_le_sq.1 hsq
      rwa [abs_of_nonneg hnn] at this
    calc |maZ X c (w τ) j| = |(maZ X c (w τ) j - maZ X c vf j) + maZ X c vf j| := by ring_nf
      _ ≤ |maZ X c (w τ) j - maZ X c vf j| + |maZ X c vf j| := abs_add_le _ _
      _ ≤ 3 * C₀ * (Real.exp C₀ + 1) * q + Real.exp C₀ * q := add_le_add hdiff hzf_le
      _ = (3 * C₀ * (Real.exp C₀ + 1) + Real.exp C₀) * q := by ring
  have hw0 : w 0 = vf := by funext i; simp [w]
  have hw1 : w 1 = v' := by funext i; simp [w]
  refine ⟨?_, ?_⟩
  · simpa [hw1] using hw_z 1 ⟨zero_le_one, le_rfl⟩
  · -- MVT for `τ ↦ z_j(w τ)` on `[0, 1]`.
    have hder : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun r => maZ X c (w r) j)
          (∑ i ∈ X, maH X c (w τ) j i * (v' i - vf i)) τ := by
      intro τ hτ
      exact b10_hasDerivAt_maZ X c vf (fun i => v' i - vf i) τ (hB.1 _ (hw_cube τ hτ)).ne' hj
    obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope
      (fun r => maZ X c (w r) j) (fun τ => ∑ i ∈ X, maH X c (w τ) j i * (v' i - vf i))
      zero_lt_one (fun τ hτ => (hder τ hτ).continuousAt.continuousWithinAt)
      (fun τ hτ => hder τ (Set.Ioo_subset_Icc_self hτ))
    rw [sub_zero, div_one, hw0, hw1] at hξeq
    have hξIcc : ξ ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hξ
    have hξcube : w ξ ∈ cube X := hw_cube ξ hξIcc
    -- Bound `∑_{i∈X} H_{ji}(w ξ)² ≤ (Kz + 1)² q²`.
    have hHsq : ∑ i ∈ X, maH X c (w ξ) j i ^ 2 ≤ (Kz + 1) ^ 2 * q ^ 2 := by
      rw [← Finset.add_sum_erase X (fun i => maH X c (w ξ) j i ^ 2) hj]
      have hdiag : maH X c (w ξ) j j ^ 2 ≤ Kz ^ 2 * q ^ 2 := by
        have h1 : |maZ X c (w ξ) j| ≤ C₀ := hB.2.1 _ hξcube j hj
        have h2 : |maZ X c (w ξ) j| ≤ (3 * C₀ * (Real.exp C₀ + 1) + Real.exp C₀) * q :=
          hw_z ξ hξIcc
        have hsq : maZ X c (w ξ) j ^ 2 ≤ Kz * q := by
          calc maZ X c (w ξ) j ^ 2 = |maZ X c (w ξ) j| * |maZ X c (w ξ) j| := by
                rw [← sq_abs, sq]
            _ ≤ C₀ * ((3 * C₀ * (Real.exp C₀ + 1) + Real.exp C₀) * q) :=
                mul_le_mul h1 h2 (abs_nonneg _) hC₀
            _ = Kz * q := by ring
        have hpow := pow_le_pow_left₀ (sq_nonneg _) hsq 2
        simp only [maH, if_true, neg_sq]
        calc (maZ X c (w ξ) j ^ 2) ^ 2 ≤ (Kz * q) ^ 2 := hpow
          _ = Kz ^ 2 * q ^ 2 := by ring
      have hoff : ∑ i ∈ X.erase j, maH X c (w ξ) j i ^ 2 ≤ q ^ 2 := by
        have hsym : ∑ i ∈ X.erase j, maH X c (w ξ) j i ^ 2 =
            ∑ i ∈ X.erase j, maH X c (w ξ) i j ^ 2 :=
          Finset.sum_congr rfl fun i _ => by rw [b10_maH_symm]
        rw [hsym]
        have hR := (b10_sum_maH_sq_le_maR_sq hB hξcube hj).2
        have hRq : maR X c j ^ 2 ≤ q ^ 2 :=
          pow_le_pow_left₀ hR0 (le_add_of_nonneg_right (abs_nonneg _)) 2
        exact hR.trans hRq
      have hKz0 : 0 ≤ Kz := by
        have := Real.exp_pos C₀
        positivity
      nlinarith [sq_nonneg q]
    have hcs := b10_cs X (fun i => maH X c (w ξ) j i) (fun i => v' i - vf i)
    rw [hξeq] at hcs
    have hsq : (maZ X c v' j - maZ X c vf j) ^ 2 ≤
        (3 * (Real.exp C₀ + 1) * (Kz + 1) * q ^ 2) ^ 2 := by
      calc (maZ X c v' j - maZ X c vf j) ^ 2
          ≤ (∑ i ∈ X, maH X c (w ξ) j i ^ 2) * (∑ i ∈ X, (v' i - vf i) ^ 2) := hcs
        _ ≤ ((Kz + 1) ^ 2 * q ^ 2) * (3 * (Real.exp C₀ + 1) * q) ^ 2 :=
            mul_le_mul hHsq hdv_sq (Finset.sum_nonneg fun i _ => sq_nonneg _) (by positivity)
        _ = (3 * (Real.exp C₀ + 1) * (Kz + 1) * q ^ 2) ^ 2 := by ring
    have hnn : 0 ≤ 3 * (Real.exp C₀ + 1) * (Kz + 1) * q ^ 2 := by
      have := Real.exp_pos C₀
      positivity
    have := sq_le_sq.1 hsq
    rwa [abs_of_nonneg hnn] at this

/-- One-sign `dS` difference bound (`paper/parts/scores.tex:113`). -/
theorem b10_branch_dS_diff (H_ma_taylor : MATaylorStmt) {C₀ A ρ : ℝ} (hC₀ : 0 ≤ C₀)
    (hA : 2 * C₀ + 1 ≤ A) (hρ : ρ = 1 ∨ ρ = -1) [Fintype ι] {X : Finset ι} {c : Finset ι → ℝ}
    (hB : MABounds X c C₀) {u : ι → ℝ} (hu : u ∈ cube X) {j : ι} (hj : j ∈ X)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {h h' : ι → ℝ × ℝ}
    (hh : IsSMax X c A ρ u h) (hh' : IsSMax X c A ρ (Function.update u j s) h') :
    let q := maR X c j + |maZ X c (vmap u h) j|
    let Lz := 3 * C₀ * (Real.exp C₀ + 1) + Real.exp C₀
    |(1 - (h' j).1 - (h' j).2) * maZ X c (vmap (Function.update u j s) h') j -
        (1 - (h j).1 - (h j).2) * maZ X c (vmap u h) j| ≤
      (3 * (Real.exp C₀ + 1) * (C₀ * Lz + 1) + Real.exp C₀ + 4 * (Real.exp C₀ + 1) * Lz) *
        q ^ 2 := by
  intro q Lz
  set u' : ι → ℝ := Function.update u j s
  set vf : ι → ℝ := vmap u' h
  set v' : ι → ℝ := vmap u' h'
  have hu' : u' ∈ cube X := b10_update_mem_cube hu j hs0 hs1
  have hv : vmap u h ∈ cube X := b10_vmap_mem_cube hu hh.1
  have hvf : vf ∈ cube X := b10_vmap_mem_cube hu' hh.1
  have hR0 : 0 ≤ maR X c j := (b10_sum_maH_sq_le_maR_sq hB hv hj).1
  have hq0 : 0 ≤ q := add_nonneg hR0 (abs_nonneg _)
  have hvf_eq : vf = Function.update (vmap u h) j (vf j) := by
    funext i
    by_cases hij : i = j
    · subst hij; simp [vf]
    · simp only [Function.update_of_ne hij, vf, vmap, u']
  have hvfj := hvf j hj
  -- 1. `|z_j(v_f) − z_j(v)| ≤ e^{C₀} q²`.
  have h1 : |maZ X c vf j - maZ X c (vmap u h) j| ≤ Real.exp C₀ * q ^ 2 := by
    have hs := (b10_shift_z_bounds hB hv hj hvfj.1 hvfj.2).2.1
    rw [← hvf_eq] at hs
    have hzq : maZ X c (vmap u h) j ^ 2 ≤ q ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_left hR0) 2
    exact hs.trans (mul_le_mul_of_nonneg_left hzq (Real.exp_pos C₀).le)
  -- 2. `|z_j(v')| ≤ Lz q` and `|z_j(v') − z_j(v_f)| ≤ 3 (e^{C₀}+1)(C₀ Lz + 1) q²`.
  obtain ⟨hz'_le, h2⟩ := b10_last_move_z_j H_ma_taylor hC₀ hA hρ hB hu hj hs0 hs1 hh hh'
  -- 3. `|((h' j).1 − (h j).1) + ((h' j).2 − (h j).2)| ≤ 4 (e^{C₀}+1) q`.
  have hδj : |((h' j).1 - (h j).1) + ((h' j).2 - (h j).2)| ≤ 4 * (Real.exp C₀ + 1) * q := by
    have hδ := (b10_opt_stability H_ma_taylor hC₀ hA hρ hB hu hj hs0 hs1 hh hh').2.2.2
    have hterm : ((h' j).1 - (h j).1) ^ 2 + ((h' j).2 - (h j).2) ^ 2 ≤
        ∑ i ∈ X, (((h' i).1 - (h i).1) ^ 2 + ((h' i).2 - (h i).2) ^ 2) :=
      Finset.single_le_sum (f := fun i => ((h' i).1 - (h i).1) ^ 2 + ((h' i).2 - (h i).2) ^ 2)
        (fun i _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) hj
    have hsq : (((h' j).1 - (h j).1) + ((h' j).2 - (h j).2)) ^ 2 ≤
        (4 * (Real.exp C₀ + 1) * q) ^ 2 := by
      have h2sq : (((h' j).1 - (h j).1) + ((h' j).2 - (h j).2)) ^ 2 ≤
          2 * (((h' j).1 - (h j).1) ^ 2 + ((h' j).2 - (h j).2) ^ 2) := by
        nlinarith [sq_nonneg (((h' j).1 - (h j).1) - ((h' j).2 - (h j).2))]
      have hle := hterm.trans hδ
      linarith
    have hnn : 0 ≤ 4 * (Real.exp C₀ + 1) * q := by
      have := Real.exp_pos C₀
      positivity
    have := sq_le_sq.1 hsq
    rwa [abs_of_nonneg hnn] at this
  -- Combine via the identity `(1−h'1−h'2)z' − (1−h1−h2)z = (1−h1−h2)(z'−z) − (δ1+δ2)z'`.
  have hcoef : |1 - (h j).1 - (h j).2| ≤ 1 := by
    obtain ⟨a1, a2, a3, a4⟩ := (hh.1 j).1 hj
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hdecomp : (1 - (h' j).1 - (h' j).2) * maZ X c v' j -
      (1 - (h j).1 - (h j).2) * maZ X c (vmap u h) j =
      (1 - (h j).1 - (h j).2) * ((maZ X c v' j - maZ X c vf j) +
        (maZ X c vf j - maZ X c (vmap u h) j)) -
      (((h' j).1 - (h j).1) + ((h' j).2 - (h j).2)) * maZ X c v' j := by
    ring
  rw [hdecomp]
  have hA1 : |(1 - (h j).1 - (h j).2) * ((maZ X c v' j - maZ X c vf j) +
      (maZ X c vf j - maZ X c (vmap u h) j))| ≤
      3 * (Real.exp C₀ + 1) * (C₀ * Lz + 1) * q ^ 2 + Real.exp C₀ * q ^ 2 := by
    rw [abs_mul]
    calc |1 - (h j).1 - (h j).2| *
            |(maZ X c v' j - maZ X c vf j) + (maZ X c vf j - maZ X c (vmap u h) j)|
        ≤ 1 * (|maZ X c v' j - maZ X c vf j| + |maZ X c vf j - maZ X c (vmap u h) j|) :=
          mul_le_mul hcoef (abs_add_le _ _) (abs_nonneg _) zero_le_one
      _ = |maZ X c v' j - maZ X c vf j| + |maZ X c vf j - maZ X c (vmap u h) j| := one_mul _
      _ ≤ _ := add_le_add h2 h1
  have hA2 : |(((h' j).1 - (h j).1) + ((h' j).2 - (h j).2)) * maZ X c v' j| ≤
      4 * (Real.exp C₀ + 1) * Lz * q ^ 2 := by
    rw [abs_mul]
    calc |((h' j).1 - (h j).1) + ((h' j).2 - (h j).2)| * |maZ X c v' j|
        ≤ (4 * (Real.exp C₀ + 1) * q) * (Lz * q) :=
          mul_le_mul hδj hz'_le (abs_nonneg _) (by have := Real.exp_pos C₀; positivity)
      _ = 4 * (Real.exp C₀ + 1) * Lz * q ^ 2 := by ring
  calc |(1 - (h j).1 - (h j).2) * ((maZ X c v' j - maZ X c vf j) +
          (maZ X c vf j - maZ X c (vmap u h) j)) -
          (((h' j).1 - (h j).1) + ((h' j).2 - (h j).2)) * maZ X c v' j|
      ≤ |(1 - (h j).1 - (h j).2) * ((maZ X c v' j - maZ X c vf j) +
          (maZ X c vf j - maZ X c (vmap u h) j))| +
        |(((h' j).1 - (h j).1) + ((h' j).2 - (h j).2)) * maZ X c v' j| := abs_sub _ _
    _ ≤ (3 * (Real.exp C₀ + 1) * (C₀ * Lz + 1) * q ^ 2 + Real.exp C₀ * q ^ 2) +
        4 * (Real.exp C₀ + 1) * Lz * q ^ 2 := add_le_add hA1 hA2
    _ = (3 * (Real.exp C₀ + 1) * (C₀ * Lz + 1) + Real.exp C₀ + 4 * (Real.exp C₀ + 1) * Lz) *
          q ^ 2 := by ring

/-- Core proof of `B10Stmt` from `MATaylorStmt` (`proof/scores.md:45`). -/
theorem b10_main (H_ma_taylor : MATaylorStmt) : B10Stmt := by
  intro C₀ A hC₀ hA
  set E : ℝ := Real.exp C₀ + 1
  set Lz : ℝ := 3 * C₀ * E + Real.exp C₀
  set C1 : ℝ := 8 * C₀ * E ^ 2 + 2 * Real.exp C₀ + 1
  set C2 : ℝ := 2 * (3 * E * (C₀ * Lz + 1) + Real.exp C₀ + 4 * E * Lz)
  set C : ℝ := max C1 C2
  have hC0 : 0 ≤ C := le_trans (by have := Real.exp_pos C₀; positivity) (le_max_left C1 C2)
  refine ⟨C, hC0, ?_⟩
  intro ι _ _ X c hB u hu j hj hp hm hhp hhm s hs0 hs1 hp' hm' hhp' hhm'
  set u' : ι → ℝ := Function.update u j s
  set Q : ℝ := qRedraw X c j u hp hm
  set qp : ℝ := maR X c j + |maZ X c (vmap u hp) j|
  set qm : ℝ := maR X c j + |maZ X c (vmap u hm) j|
  have hvp : vmap u hp ∈ cube X := b10_vmap_mem_cube hu hhp.1
  have hvm : vmap u hm ∈ cube X := b10_vmap_mem_cube hu hhm.1
  have hR0 : 0 ≤ maR X c j := (b10_sum_maH_sq_le_maR_sq hB hu hj).1
  have hRle : maR X c j ≤ C₀ := b10_maR_le hB hu hj
  have hqp0 : 0 ≤ qp := add_nonneg hR0 (abs_nonneg _)
  have hqm0 : 0 ≤ qm := add_nonneg hR0 (abs_nonneg _)
  have hqpQ : qp ≤ Q := by
    unfold Q qRedraw qp
    linarith [abs_nonneg (maZ X c u j), abs_nonneg (maZ X c (vmap u hm) j)]
  have hqmQ : qm ≤ Q := by
    unfold Q qRedraw qm
    linarith [abs_nonneg (maZ X c u j), abs_nonneg (maZ X c (vmap u hp) j)]
  have hqpC : qp ≤ 2 * C₀ := by
    have := hB.2.1 _ hvp j hj
    linarith
  have hqmC : qm ≤ 2 * C₀ := by
    have := hB.2.1 _ hvm j hj
    linarith
  have hQ0 : 0 ≤ Q := hqp0.trans hqpQ
  constructor
  · -- First inequality: `|S(u') − S(u)| + |dS_j(u)| ≤ C Q`.
    obtain ⟨hfp, hgp0, hgp, -⟩ :=
      b10_opt_stability H_ma_taylor hC₀ hA (Or.inl rfl) hB hu hj hs0 hs1 hhp hhp'
    obtain ⟨hfm, hgm0, hgm, -⟩ :=
      b10_opt_stability H_ma_taylor hC₀ hA (Or.inr rfl) hB hu hj hs0 hs1 hhm hhm'
    have hSp : |sObj X c A 1 u' hp' - sObj X c A 1 u hp| ≤
        (4 * C₀ * E ^ 2 + Real.exp C₀) * Q := by
      have h1 : |sObj X c A 1 u' hp' - sObj X c A 1 u hp| ≤
          |sObj X c A 1 u' hp' - sObj X c A 1 u' hp| +
            |sObj X c A 1 u' hp - sObj X c A 1 u hp| := by
        have : sObj X c A 1 u' hp' - sObj X c A 1 u hp =
            (sObj X c A 1 u' hp' - sObj X c A 1 u' hp) +
              (sObj X c A 1 u' hp - sObj X c A 1 u hp) := by ring
        rw [this]; exact abs_add_le _ _
      rw [abs_of_nonneg hgp0] at h1
      have hqp2 : qp ^ 2 ≤ 2 * C₀ * Q := by
        calc qp ^ 2 = qp * qp := sq qp
          _ ≤ (2 * C₀) * Q := mul_le_mul hqpC hqpQ hqp0 (by linarith)
      have hzu : |maZ X c u j| + |maZ X c (vmap u hp) j| ≤ Q := by
        unfold Q qRedraw
        linarith [hR0, abs_nonneg (maZ X c (vmap u hm) j)]
      have hE2 : 0 ≤ 2 * E ^ 2 := by positivity
      calc |sObj X c A 1 u' hp' - sObj X c A 1 u hp|
          ≤ 2 * E ^ 2 * qp ^ 2 + Real.exp C₀ * (|maZ X c u j| + |maZ X c (vmap u hp) j|) :=
            h1.trans (add_le_add hgp hfp)
        _ ≤ 2 * E ^ 2 * (2 * C₀ * Q) + Real.exp C₀ * Q :=
            add_le_add (mul_le_mul_of_nonneg_left hqp2 hE2)
              (mul_le_mul_of_nonneg_left hzu (Real.exp_pos C₀).le)
        _ = (4 * C₀ * E ^ 2 + Real.exp C₀) * Q := by ring
    have hSm : |sObj X c A (-1) u' hm' - sObj X c A (-1) u hm| ≤
        (4 * C₀ * E ^ 2 + Real.exp C₀) * Q := by
      have h1 : |sObj X c A (-1) u' hm' - sObj X c A (-1) u hm| ≤
          |sObj X c A (-1) u' hm' - sObj X c A (-1) u' hm| +
            |sObj X c A (-1) u' hm - sObj X c A (-1) u hm| := by
        have : sObj X c A (-1) u' hm' - sObj X c A (-1) u hm =
            (sObj X c A (-1) u' hm' - sObj X c A (-1) u' hm) +
              (sObj X c A (-1) u' hm - sObj X c A (-1) u hm) := by ring
        rw [this]; exact abs_add_le _ _
      rw [abs_of_nonneg hgm0] at h1
      have hqm2 : qm ^ 2 ≤ 2 * C₀ * Q := by
        calc qm ^ 2 = qm * qm := sq qm
          _ ≤ (2 * C₀) * Q := mul_le_mul hqmC hqmQ hqm0 (by linarith)
      have hzu : |maZ X c u j| + |maZ X c (vmap u hm) j| ≤ Q := by
        unfold Q qRedraw
        linarith [hR0, abs_nonneg (maZ X c (vmap u hp) j)]
      have hE2 : 0 ≤ 2 * E ^ 2 := by positivity
      calc |sObj X c A (-1) u' hm' - sObj X c A (-1) u hm|
          ≤ 2 * E ^ 2 * qm ^ 2 + Real.exp C₀ * (|maZ X c u j| + |maZ X c (vmap u hm) j|) :=
            h1.trans (add_le_add hgm hfm)
        _ ≤ 2 * E ^ 2 * (2 * C₀ * Q) + Real.exp C₀ * Q :=
            add_le_add (mul_le_mul_of_nonneg_left hqm2 hE2)
              (mul_le_mul_of_nonneg_left hzu (Real.exp_pos C₀).le)
        _ = (4 * C₀ * E ^ 2 + Real.exp C₀) * Q := by ring
    have hSdiff : |sFun X c A u' - sFun X c A u| ≤
        (8 * C₀ * E ^ 2 + 2 * Real.exp C₀) * Q := by
      rw [b10_sFun_eq hhp' hhm', b10_sFun_eq hhp hhm]
      have : (sObj X c A 1 u' hp' + sObj X c A (-1) u' hm') -
          (sObj X c A 1 u hp + sObj X c A (-1) u hm) =
          (sObj X c A 1 u' hp' - sObj X c A 1 u hp) +
            (sObj X c A (-1) u' hm' - sObj X c A (-1) u hm) := by ring
      rw [this]
      calc |(sObj X c A 1 u' hp' - sObj X c A 1 u hp) +
              (sObj X c A (-1) u' hm' - sObj X c A (-1) u hm)|
          ≤ |sObj X c A 1 u' hp' - sObj X c A 1 u hp| +
              |sObj X c A (-1) u' hm' - sObj X c A (-1) u hm| := abs_add_le _ _
        _ ≤ _ := add_le_add hSp hSm
        _ = (8 * C₀ * E ^ 2 + 2 * Real.exp C₀) * Q := by ring
    have hdS : |dS X c j u hp hm| ≤ Q := by
      have heq : dS X c j u hp hm =
          (1 - (hp j).1 - (hp j).2) * maZ X c (vmap u hp) j -
            (1 - (hm j).1 - (hm j).2) * maZ X c (vmap u hm) j := by
        unfold dS; ring
      rw [heq]
      have hcp : |1 - (hp j).1 - (hp j).2| ≤ 1 := by
        obtain ⟨a1, a2, a3, a4⟩ := (hhp.1 j).1 hj
        exact abs_le.2 ⟨by linarith, by linarith⟩
      have hcm : |1 - (hm j).1 - (hm j).2| ≤ 1 := by
        obtain ⟨a1, a2, a3, a4⟩ := (hhm.1 j).1 hj
        exact abs_le.2 ⟨by linarith, by linarith⟩
      calc |(1 - (hp j).1 - (hp j).2) * maZ X c (vmap u hp) j -
              (1 - (hm j).1 - (hm j).2) * maZ X c (vmap u hm) j|
          ≤ |(1 - (hp j).1 - (hp j).2) * maZ X c (vmap u hp) j| +
              |(1 - (hm j).1 - (hm j).2) * maZ X c (vmap u hm) j| := abs_sub _ _
        _ = |1 - (hp j).1 - (hp j).2| * |maZ X c (vmap u hp) j| +
              |1 - (hm j).1 - (hm j).2| * |maZ X c (vmap u hm) j| := by
            rw [abs_mul, abs_mul]
        _ ≤ 1 * |maZ X c (vmap u hp) j| + 1 * |maZ X c (vmap u hm) j| :=
            add_le_add (mul_le_mul_of_nonneg_right hcp (abs_nonneg _))
              (mul_le_mul_of_nonneg_right hcm (abs_nonneg _))
        _ ≤ Q := by
            unfold Q qRedraw
            linarith [hR0, abs_nonneg (maZ X c u j)]
    have hC1 : C1 ≤ C := le_max_left C1 C2
    calc |sFun X c A u' - sFun X c A u| + |dS X c j u hp hm|
        ≤ (8 * C₀ * E ^ 2 + 2 * Real.exp C₀) * Q + Q := add_le_add hSdiff hdS
      _ = C1 * Q := by simp only [C1]; ring
      _ ≤ C * Q := mul_le_mul_of_nonneg_right hC1 hQ0
  · -- Second inequality: `|dS_j(u') − dS_j(u)| ≤ C Q²`.
    have hbp := b10_branch_dS_diff H_ma_taylor hC₀ hA (Or.inl rfl) hB hu hj hs0 hs1 hhp hhp'
    have hbm := b10_branch_dS_diff H_ma_taylor hC₀ hA (Or.inr rfl) hB hu hj hs0 hs1 hhm hhm'
    have hqp2 : qp ^ 2 ≤ Q ^ 2 := pow_le_pow_left₀ hqp0 hqpQ 2
    have hqm2 : qm ^ 2 ≤ Q ^ 2 := pow_le_pow_left₀ hqm0 hqmQ 2
    have hK0 : 0 ≤ 3 * E * (C₀ * Lz + 1) + Real.exp C₀ + 4 * E * Lz := by
      have := Real.exp_pos C₀
      positivity
    have hdiff : dS X c j u' hp' hm' - dS X c j u hp hm =
        ((1 - (hp' j).1 - (hp' j).2) * maZ X c (vmap u' hp') j -
          (1 - (hp j).1 - (hp j).2) * maZ X c (vmap u hp) j) -
        ((1 - (hm' j).1 - (hm' j).2) * maZ X c (vmap u' hm') j -
          (1 - (hm j).1 - (hm j).2) * maZ X c (vmap u hm) j) := by
      unfold dS; ring
    rw [hdiff]
    have hC2 : C2 ≤ C := le_max_right C1 C2
    calc |((1 - (hp' j).1 - (hp' j).2) * maZ X c (vmap u' hp') j -
            (1 - (hp j).1 - (hp j).2) * maZ X c (vmap u hp) j) -
          ((1 - (hm' j).1 - (hm' j).2) * maZ X c (vmap u' hm') j -
            (1 - (hm j).1 - (hm j).2) * maZ X c (vmap u hm) j)|
        ≤ |(1 - (hp' j).1 - (hp' j).2) * maZ X c (vmap u' hp') j -
            (1 - (hp j).1 - (hp j).2) * maZ X c (vmap u hp) j| +
          |(1 - (hm' j).1 - (hm' j).2) * maZ X c (vmap u' hm') j -
            (1 - (hm j).1 - (hm j).2) * maZ X c (vmap u hm) j| := abs_sub _ _
      _ ≤ (3 * E * (C₀ * Lz + 1) + Real.exp C₀ + 4 * E * Lz) * qp ^ 2 +
          (3 * E * (C₀ * Lz + 1) + Real.exp C₀ + 4 * E * Lz) * qm ^ 2 := add_le_add hbp hbm
      _ ≤ (3 * E * (C₀ * Lz + 1) + Real.exp C₀ + 4 * E * Lz) * Q ^ 2 +
          (3 * E * (C₀ * Lz + 1) + Real.exp C₀ + 4 * E * Lz) * Q ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hqp2 hK0) (mul_le_mul_of_nonneg_left hqm2 hK0)
      _ = C2 * Q ^ 2 := by simp only [C2]; ring
      _ ≤ C * Q ^ 2 := mul_le_mul_of_nonneg_right hC2 (sq_nonneg Q)

set_option linter.unusedVariables false in
/-- Frozen node `b10` in the round-1 `PlanSig.b10` signature (`SCScoresNodes.lean:60`). -/
theorem b10 (H_s_max : _root_.CritFPTAS.SCScores.SMaxStmt)
    (H_s_compare : _root_.CritFPTAS.SCScores.SCompareStmt)
    (H_q_sq : _root_.CritFPTAS.SCScores.QSqStmt)
    (H_ma_taylor : _root_.CritFPTAS.SCScores.MATaylorStmt) : B10Stmt :=
  b10_main H_ma_taylor

end b10_main

end N

/-- Frozen node `b10` in the skeleton namespace (`SCScoresNodes.lean:60`, `proof/scores.md:45`). -/
theorem b10_proof : B10Stmt :=
  N.b10_main N.b10_ma_taylor

end SCScores
end CritFPTAS
