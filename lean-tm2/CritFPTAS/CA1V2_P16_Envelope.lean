import CritFPTAS.CA1V2_P16_Static
import CritFPTAS.CA1V2_P16_Loads

/-!
# P16. Forecast rows and singleton loads

Static forecast rows are charged to the D6 baseline. Factorized
one-site majorants bound the square sum of the incident charges.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.Envelope
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words

variable {d m : ℕ}

lemma spinV_mem {V : Type} [DecidableEq V] (I : Finset V) (v : V) :
    0 ≤ spinV I v ∧ spinV I v ≤ 1 := by
  unfold spinV
  split_ifs <;> norm_num

lemma vacancy_norm_le (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (η : Ω L p x) (j : ℕ) : ‖D8.vacancy L p x w η j‖ ≤ 1 := by
  unfold D8.vacancy
  obtain ⟨h0, h1⟩ := spinV_mem η.1.1 (D6.vertex x w j)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  linarith

lemma multiplier_norm_le (hd : 2 ≤ d) (x : Instc d) (w : Word d x.t) (q : D4.Inc d) :
    ‖D8.multiplier x w q‖ ≤ (d : ℝ) - 1 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold D8.multiplier
  split_ifs
  · rw [show (1 : ℂ) - (d : ℂ) = ((1 - (d : ℝ) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  · simp
    linarith

/-- A static forecast row is bounded by its D6 baseline (levels.md:244). -/
theorem fore_static_row_le (hd : 2 ≤ d) (L : Plan d) (p : Par) (x : Instc d)
    (w : Word d x.t) (η : Ω L p x) (I : IRec2 d) (q : D4.Inc d) (v : ℂ)
    (i : D6.Index d x.t) (hi : D6.index x I q = some i)
    (hch : q.1.ch = .fore) (hst : q.1.term = .static) :
    ‖D8.row L p x w η I q v‖ ≤
      ((d : ℝ) - 1) * |D6.baseline x w L (D6.observed x L p η.1) i| := by
  unfold D8.row
  rw [hi]
  simp only [hst, reduceCtorEq, if_false]
  unfold D8.before
  simp only [hch, hst]
  rw [norm_mul, norm_mul]
  have hm := multiplier_norm_le hd x w q
  have hv := vacancy_norm_le L p x w η q.1.pos
  rw [Complex.norm_real, Real.norm_eq_abs]
  have hb := abs_nonneg (D6.baseline x w L (D6.observed x L p η.1) i)
  calc ‖D8.multiplier x w q‖ * (‖D8.vacancy L p x w η q.1.pos‖ *
        |D6.baseline x w L (D6.observed x L p η.1) i|)
      ≤ ((d : ℝ) - 1) * (1 * |D6.baseline x w L (D6.observed x L p η.1) i|) := by
        gcongr
        · linarith [norm_nonneg (D8.multiplier x w q)]
    _ = _ := by ring

/-- Factorized singleton majorants bound the incident square load
(ties.md:12, §2). -/
theorem singleton_loads {ι : Type} [DecidableEq ι] [Fintype ι] (f : Finset ι → ℝ)
    (h0 : 0 < f ∅) (hf : ∀ J, 0 ≤ f J)
    (hfac : ∀ j S, j ∉ S → f (insert j S) ≤ f {j} / f ∅ * f S)
    (r : ι → ℝ) (_hr : ∀ j, 0 ≤ r j) (hm : ∀ j, f {j} ≤ r j * f ∅) :
    ∑ j, Copies.weight (P16.Incident.charge f) j ^ 2 ≤ ∑ j, r j ^ 2 := by
  refine Finset.sum_le_sum fun j _ => ?_
  rw [P16.Incident.load_of_independent f h0 hf j (hfac j)]
  have h1 : f {j} / f ∅ ≤ r j := (div_le_iff₀ h0).mpr (hm j)
  have h2 : 0 ≤ f {j} / f ∅ := div_nonneg (hf _) h0.le
  exact pow_le_pow_left₀ h2 h1 2

/-- A nonnegative kernel with bounded row and column sums is a Schur
contraction on the square norm (combination.md:58). -/
theorem schur {ι κ : Type} [Fintype ι] [Fintype κ]
    (K : ι → κ → ℝ) (W : κ → ℝ) {A B : ℝ}
    (hA : 0 ≤ A) (_hB : 0 ≤ B)
    (hK : ∀ j i, 0 ≤ K j i) (_hW : ∀ i, 0 ≤ W i)
    (hrow : ∀ j, ∑ i, K j i ≤ A) (hcol : ∀ i, ∑ j, K j i ≤ B) :
    ∑ j, (∑ i, K j i * W i) ^ 2 ≤ A * B * ∑ i, W i ^ 2 := by
  have hstep (j : ι) : (∑ i, K j i * W i) ^ 2 ≤ A * ∑ i, K j i * W i ^ 2 := by
    have he : (∑ i, K j i * W i) =
        ∑ i, Real.sqrt (K j i) * (Real.sqrt (K j i) * W i) :=
      sum_congr rfl fun i _ => by rw [← mul_assoc, Real.mul_self_sqrt (hK j i)]
    rw [he]
    refine (sum_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt (K j i))
      (fun i => Real.sqrt (K j i) * W i)).trans ?_
    have hK' : ∑ i, Real.sqrt (K j i) ^ 2 = ∑ i, K j i :=
      sum_congr rfl fun i _ => Real.sq_sqrt (hK j i)
    have hW' : ∑ i, (Real.sqrt (K j i) * W i) ^ 2 = ∑ i, K j i * W i ^ 2 :=
      sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (hK j i)]
    rw [hK', hW']
    exact mul_le_mul_of_nonneg_right (hrow j)
      (sum_nonneg fun i _ => mul_nonneg (hK j i) (sq_nonneg _))
  calc
    ∑ j, (∑ i, K j i * W i) ^ 2
        ≤ ∑ j, A * ∑ i, K j i * W i ^ 2 := sum_le_sum fun j _ => hstep j
    _ = A * ∑ i, (∑ j, K j i) * W i ^ 2 := by
        rw [← Finset.mul_sum, sum_comm]
        exact congrArg (A * ·) (sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm)
    _ ≤ A * ∑ i, B * W i ^ 2 := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) hA
        exact mul_le_mul_of_nonneg_right (hcol i) (sq_nonneg _)
    _ = A * B * ∑ i, W i ^ 2 := by rw [← Finset.mul_sum, mul_assoc]

/-- Singletons priced at marked sites are charged to the forecast at
its final name. The degree and span prices are in the kernel bounds. -/
theorem named_loads {ι κ : Type} [Fintype ι] [Fintype κ]
    (f : Finset ι → ℝ) (K : ι → κ → ℝ) (W : κ → ℝ) {a A B : ℝ}
    (ha : 0 ≤ a) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hK : ∀ j i, 0 ≤ K j i) (hW : ∀ i, 0 ≤ W i)
    (hrow : ∀ j, ∑ i, K j i ≤ A) (hcol : ∀ i, ∑ j, K j i ≤ B)
    (hm : ∀ j, f {j} ≤ a * (∑ i, K j i * W i) * f ∅) :
    ∃ r : ι → ℝ, (∀ j, 0 ≤ r j) ∧
      (∀ j, f {j} ≤ r j * f ∅) ∧
      ∑ j, r j ^ 2 ≤ a ^ 2 * (A * B) * ∑ i, W i ^ 2 := by
  let r := fun j => a * ∑ i, K j i * W i
  have hr (j : ι) : 0 ≤ r j :=
    mul_nonneg ha (sum_nonneg fun i _ => mul_nonneg (hK j i) (hW i))
  refine ⟨r, hr, fun j => hm j, ?_⟩
  have hs := schur K W hA hB hK hW hrow hcol
  calc
    ∑ j, r j ^ 2 = a ^ 2 * ∑ j, (∑ i, K j i * W i) ^ 2 := by
      rw [Finset.mul_sum]
      exact sum_congr rfl fun j _ => by dsimp only [r]; ring
    _ ≤ a ^ 2 * (A * B * ∑ i, W i ^ 2) :=
      mul_le_mul_of_nonneg_left hs (sq_nonneg a)
    _ = a ^ 2 * (A * B) * ∑ i, W i ^ 2 := by ring

/-- The named singleton bound and the factorized marked envelope give
one square-load estimate at the forecast score. -/
theorem named_singleton_loads {ι κ : Type} [DecidableEq ι] [Fintype ι] [Fintype κ]
    (f : Finset ι → ℝ) (h0 : 0 < f ∅) (hf : ∀ J, 0 ≤ f J)
    (hfac : ∀ j S, j ∉ S → f (insert j S) ≤ f {j} / f ∅ * f S)
    (K : ι → κ → ℝ) (W : κ → ℝ) {a A B : ℝ}
    (ha : 0 ≤ a) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hK : ∀ j i, 0 ≤ K j i) (hW : ∀ i, 0 ≤ W i)
    (hrow : ∀ j, ∑ i, K j i ≤ A) (hcol : ∀ i, ∑ j, K j i ≤ B)
    (hm : ∀ j, f {j} ≤ a * (∑ i, K j i * W i) * f ∅) :
    ∑ j, Copies.weight (P16.Incident.charge f) j ^ 2 ≤
      a ^ 2 * (A * B) * ∑ i, W i ^ 2 := by
  obtain ⟨r, hr, hm', hs⟩ := named_loads f K W ha hA hB hK hW hrow hcol hm
  exact (singleton_loads f h0 hf hfac r hr hm').trans hs

end CritFPTAS.CA1V2J.P16.Envelope
end
