import CriticalCounting.Walks.Prop31.Predict.Predict

/-!
# Walks paper §9.2, (eq:predict): the prediction lemma (blueprint B4.2.9, assembly)

Paper (*Critical Ising and hard-core counting by compressing walks*, §9.2):

> Except on raw mass `e^{−cL⁴}`,
>   `(Σ_{t<σ_0} b'_t)² ⪯ Σ_{t<σ_0} M_t^{2−r} Q_t + δ`,                              (eq:predict)
> where both sums start with the run. [...] Sum using Cauchy–Schwarz over bins.

Blueprint B4.2.9 (A-predict): outside an event of probability `≤ C L⁴ log(4H) 2^{−L⁴}`,
`(Σ_{t=k_0}^{τ−1} β_t)² ≤ C L⁸ log²(C_βC_M/δ) · Σ_{t=k_0}^{τ−1} μ_t^{2−r} Q_t + 2H²δ⁴`.
*Use:* on `Ω_j = Word d ℓ_j` (raw law) with `[k_0, τ) = [k_0, σ_0(k_0))`, `β_t = b'_t 1[t ordinary]`,
`μ_t = M_t`, for every deterministic `k_0`; `E_2 = ∪_{k_0} E_2(k_0)`.

## What is proved

* `predict`: for `PredictData F T τ k₀ β μ C_β C_M` (stopping time `τ ≤ T`; `β, μ` adapted;
  `0 ≤ β ≤ C_β μ`, `0 ≤ μ ≤ C_M` on `[k₀, τ)`; `C_β > 0`), `η > 0`, `1 ≤ r ≤ 2`, `k ≥ 1`:
  `P( 384 k (m+1)² Σ_{t∈[k₀,τ)} μ_t^{2−r} Q_t + 2T²η² < (Σ_{t∈[k₀,τ)} β_t)² ) ≤ (m+1)² (⌊log₂T⌋+1) 2^{−k}`,
  `m = binCount η C_β C_M = lev(C_βC_M/η) ≤ log₂(C_βC_M/η)` (`binCount_le_logb`), `Q_t = predQ`.
* `predict_union`: the same simultaneously for all deterministic starts `k₀ < T` (each with its own
  stopping time `τ k₀`), probability `≤ T (m+1)² (⌊log₂T⌋+1) 2^{−k}`.

With `η = δ²`, `k = ⌈L⁴⌉`: the factor `384k(m+1)²` is `O(L⁴ · L⁴)` (`m = O(L²)` since
`log₂(C_βC_M/δ²) = O(L²)`), the additive term is `2T²δ⁴`, and the exceptional mass is
`O(L⁴ log T) 2^{−L⁴}` per start — the blueprint's statement.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Real

namespace CriticalCounting.Walks.Prop31.Predict

namespace FinFilt

variable {Ω : Type*} [Fintype Ω] {F : FinFilt Ω}
variable {T : ℕ} {τ : Ω → ℕ} {k₀ : ℕ} {β μ : ℕ → Ω → ℝ} {Cβ CM η : ℝ}

/-- The bins used: `(a, c) ∈ [0, m] × [0, m]`. -/
def bins (η Cβ CM : ℝ) : Finset (ℕ × ℕ) :=
  range (binCount η Cβ CM + 1) ×ˢ range (binCount η Cβ CM + 1)

/-- Every window time with `β_t ≥ η` lies in exactly one bin. -/
lemma sum_bins_vind (D : PredictData F T τ k₀ β μ Cβ CM) (hη : 0 < η) (t : ℕ) (ω : Ω) :
    ∑ p ∈ bins η Cβ CM, vind (InBin τ k₀ β μ η Cβ p.1 p.2) t ω =
      if k₀ ≤ t ∧ t < τ ω ∧ η ≤ β t ω then 1 else 0 := by
  classical
  set p₀ : ℕ × ℕ := (lev (β t ω / η), lev (μ t ω * Cβ / η))
  have hiff : ∀ p : ℕ × ℕ, InBin τ k₀ β μ η Cβ p.1 p.2 t ω ↔
      (k₀ ≤ t ∧ t < τ ω ∧ η ≤ β t ω) ∧ p₀ = p := by
    intro p
    unfold InBin
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      exact ⟨⟨h1, h2, h3⟩, Prod.ext h4 h5⟩
    · rintro ⟨⟨h1, h2, h3⟩, rfl⟩
      exact ⟨h1, h2, h3, rfl, rfl⟩
  simp only [vind, hiff]
  by_cases hP : k₀ ≤ t ∧ t < τ ω ∧ η ≤ β t ω
  · simp only [hP, true_and]
    rw [sum_ite_eq (bins η Cβ CM) p₀ (fun _ => (1 : ℝ)), if_pos, if_pos trivial]
    obtain ⟨h1, h2, h3⟩ := hP
    have hCβ := D.Cβ_pos
    have hβle := D.β_le t ω h1 h2
    have hμle := D.μ_le t ω h1 h2
    have hμ0 := D.μ_nonneg t ω h1 h2
    unfold bins binCount
    refine mem_product.2 ⟨mem_range.2 (Nat.lt_succ_of_le (lev_mono ?_)),
      mem_range.2 (Nat.lt_succ_of_le (lev_mono ?_))⟩
    · rw [div_le_div_iff_of_pos_right hη]
      nlinarith
    · rw [div_le_div_iff_of_pos_right hη, mul_comm]
      exact mul_le_mul_of_nonneg_left hμle hCβ.le
  · simp [hP]

/-- `Q_t ≥ 0` on the window. -/
lemma predQ_nonneg (D : PredictData F T τ k₀ β μ Cβ CM) {r : ℝ} {t : ℕ} {ω : Ω}
    (h1 : k₀ ≤ t) (h2 : t < τ ω) : 0 ≤ F.predQ τ β μ r t ω := by
  refine le_condE_of_fiber fun ω' h' => sum_nonneg fun t' ht' => ?_
  obtain ⟨htt', ht'τ⟩ := mem_Ico.1 ht'
  have h2' : t < τ ω' := (D.stop.lt_iff h').1 h2
  have := D.μ_nonneg t ω' h1 h2'
  have := D.μ_nonneg t' ω' (h1.trans htt') ht'τ
  exact mul_nonneg (rpow_nonneg (by linarith) _) (sq_nonneg _)

/-- Sums over `range T` of window-restricted terms are sums over the window `[k₀, τ)`. -/
lemma sum_range_window (D : PredictData F T τ k₀ β μ Cβ CM) (ω : Ω) (P : ℕ → Prop)
    [DecidablePred P] (g : ℕ → ℝ) :
    ∑ t ∈ range T, (if k₀ ≤ t ∧ t < τ ω ∧ P t then g t else 0) =
      ∑ t ∈ Ico k₀ (τ ω), (if P t then g t else 0) := by
  classical
  have hsub : Ico k₀ (τ ω) ⊆ range T := fun t ht =>
    mem_range.2 (lt_of_lt_of_le (mem_Ico.1 ht).2 (D.le_T ω))
  have e : (∑ t ∈ range T, if k₀ ≤ t ∧ t < τ ω ∧ P t then g t else 0) =
      ∑ t ∈ range T, if t ∈ Ico k₀ (τ ω) then (if P t then g t else 0) else 0 :=
    sum_congr rfl fun t _ => by
      by_cases h1 : k₀ ≤ t <;> by_cases h2 : t < τ ω <;> simp [mem_Ico, h1, h2]
  rw [e, sum_ite_mem, inter_eq_right.2 hsub]

/-- **The deterministic part of (eq:predict)**: if every bin satisfies the visit-counting bound,
then `(Σ_{[k₀,τ)} β)² ≤ 384k(m+1)² Σ_{[k₀,τ)} μ^{2−r}Q + 2T²η²`. -/
theorem main_of_good (D : PredictData F T τ k₀ β μ Cβ CM) (hη : 0 < η) {r : ℝ} (hr1 : 1 ≤ r)
    (hr2 : r ≤ 2) {k : ℕ} (ω : Ω)
    (hgood : ∀ p ∈ bins η Cβ CM, vN T (InBin τ k₀ β μ η Cβ p.1 p.2) 0 ω ^ 2 ≤
      16 * k * ∑ t ∈ range T, vind (InBin τ k₀ β μ η Cβ p.1 p.2) t ω *
        F.vn T (InBin τ k₀ β μ η Cβ p.1 p.2) t ω) :
    (∑ t ∈ Ico k₀ (τ ω), β t ω) ^ 2 ≤
      384 * k * ((binCount η Cβ CM : ℝ) + 1) ^ 2 *
        ∑ t ∈ Ico k₀ (τ ω), μ t ω ^ (2 - r) * F.predQ τ β μ r t ω + 2 * (T : ℝ) ^ 2 * η ^ 2 := by
  classical
  set m := binCount η Cβ CM
  set W := Ico k₀ (τ ω)
  set S : ℕ × ℕ → ℝ := fun p =>
    ∑ t ∈ range T, vind (InBin τ k₀ β μ η Cβ p.1 p.2) t ω * β t ω
  set X : ℕ → ℝ := fun t => μ t ω ^ (2 - r) * F.predQ τ β μ r t ω
  set A := ∑ p ∈ bins η Cβ CM, S p
  set R := ∑ t ∈ W, (if η ≤ β t ω then 0 else β t ω)
  -- regroup a bin-weighted sum over times
  have hregroup : ∀ f : ℕ → ℝ, ∑ p ∈ bins η Cβ CM, ∑ t ∈ range T,
      vind (InBin τ k₀ β μ η Cβ p.1 p.2) t ω * f t =
        ∑ t ∈ W, (if η ≤ β t ω then f t else 0) := by
    intro f
    rw [sum_comm, ← sum_range_window D ω (fun t => η ≤ β t ω) f]
    refine sum_congr rfl fun t _ => ?_
    rw [← sum_mul, sum_bins_vind D hη t ω]
    split_ifs <;> simp
  have hA : A = ∑ t ∈ W, (if η ≤ β t ω then β t ω else 0) := hregroup _
  have hsplit : ∑ t ∈ W, β t ω = A + R := by
    rw [hA, ← sum_add_distrib]
    exact sum_congr rfl fun t _ => by split_ifs <;> simp
  have hR0 : 0 ≤ R := sum_nonneg fun t ht => by
    split_ifs
    · exact le_rfl
    · exact D.β_nonneg t ω (mem_Ico.1 ht).1 (mem_Ico.1 ht).2
  have hRT : R ≤ T * η := by
    calc R ≤ ∑ _t ∈ W, η := sum_le_sum fun t _ => by split_ifs with h <;> [exact hη.le; linarith]
      _ = (W.card : ℝ) * η := by rw [sum_const, nsmul_eq_mul]
      _ ≤ T * η := by
          refine mul_le_mul_of_nonneg_right ?_ hη.le
          have : W.card ≤ T := by
            simp only [W, Nat.card_Ico]; have := D.le_T ω; omega
          exact_mod_cast this
  have hcard : ((bins η Cβ CM).card : ℝ) = ((m : ℝ) + 1) ^ 2 := by
    simp [bins, m, card_product]; ring
  have hCS : A ^ 2 ≤ ((m : ℝ) + 1) ^ 2 * ∑ p ∈ bins η Cβ CM, S p ^ 2 := by
    rw [← hcard]; exact sq_sum_le_card_mul_sum_sq
  have hbin : ∑ p ∈ bins η Cβ CM, S p ^ 2 ≤
      192 * k * ∑ p ∈ bins η Cβ CM, ∑ t ∈ range T,
        vind (InBin τ k₀ β μ η Cβ p.1 p.2) t ω * X t := by
    rw [mul_sum]
    exact sum_le_sum fun p hp => bin_sq_le D hη hr1 hr2 p.1 p.2 ω (hgood p hp)
  have hX : ∑ p ∈ bins η Cβ CM, ∑ t ∈ range T,
      vind (InBin τ k₀ β μ η Cβ p.1 p.2) t ω * X t ≤ ∑ t ∈ W, X t := by
    rw [hregroup]
    refine sum_le_sum fun t ht => ?_
    obtain ⟨h1, h2⟩ := mem_Ico.1 ht
    have hX0 : 0 ≤ X t :=
      mul_nonneg (rpow_nonneg (D.μ_nonneg t ω h1 h2) _) (predQ_nonneg D h1 h2)
    split_ifs <;> linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hA2 : A ^ 2 ≤ ((m : ℝ) + 1) ^ 2 * (192 * k * ∑ t ∈ W, X t) := by
    refine hCS.trans (mul_le_mul_of_nonneg_left (hbin.trans ?_) (by positivity))
    exact mul_le_mul_of_nonneg_left hX (by positivity)
  have hR2 : R ^ 2 ≤ (T * η) ^ 2 := pow_le_pow_left₀ hR0 hRT 2
  rw [hsplit]
  nlinarith [sq_nonneg (A - R)]

/-- **(eq:predict)** (B4.2.9): off probability `(m+1)²(⌊log₂T⌋+1)2^{−k}`,
`(Σ_{t∈[k₀,τ)} β_t)² ≤ 384k(m+1)² Σ_{t∈[k₀,τ)} μ_t^{2−r}Q_t + 2T²η²`, `m = lev(C_βC_M/η)`. -/
theorem predict (D : PredictData F T τ k₀ β μ Cβ CM) (hη : 0 < η) {r : ℝ} (hr1 : 1 ≤ r)
    (hr2 : r ≤ 2) {k : ℕ} (hk : 1 ≤ k) :
    F.prob (fun ω => 384 * k * ((binCount η Cβ CM : ℝ) + 1) ^ 2 *
        ∑ t ∈ Ico k₀ (τ ω), μ t ω ^ (2 - r) * F.predQ τ β μ r t ω + 2 * (T : ℝ) ^ 2 * η ^ 2 <
          (∑ t ∈ Ico k₀ (τ ω), β t ω) ^ 2) ≤
      ((binCount η Cβ CM : ℝ) + 1) ^ 2 * (Nat.log 2 T + 1) * (1 / 2 : ℝ) ^ k := by
  calc _ ≤ F.prob (fun ω => ∃ p ∈ bins η Cβ CM,
          16 * k * ∑ t ∈ range T, vind (InBin τ k₀ β μ η Cβ p.1 p.2) t ω *
            F.vn T (InBin τ k₀ β μ η Cβ p.1 p.2) t ω <
          vN T (InBin τ k₀ β μ η Cβ p.1 p.2) 0 ω ^ 2) := by
        refine prob_mono fun ω h => ?_
        by_contra hc
        push Not at hc
        exact absurd (main_of_good D hη hr1 hr2 ω hc) (not_le.2 h)
    _ ≤ ∑ p ∈ bins η Cβ CM, F.prob (fun ω =>
          16 * k * ∑ t ∈ range T, vind (InBin τ k₀ β μ η Cβ p.1 p.2) t ω *
            F.vn T (InBin τ k₀ β μ η Cβ p.1 p.2) t ω <
          vN T (InBin τ k₀ β μ η Cβ p.1 p.2) 0 ω ^ 2) := prob_exists_le _ _
    _ ≤ ∑ _p ∈ bins η Cβ CM, (Nat.log 2 T + 1 : ℝ) * (1 / 2 : ℝ) ^ k :=
        sum_le_sum fun p _ =>
          visits_predict (inBin_adapted D p.1 p.2) (fun _ _ h => inBin_lt D h) hk
    _ = _ := by
        rw [sum_const, nsmul_eq_mul]
        simp [bins, card_product]; ring

/-- **(eq:predict) for all deterministic starts at once** (the blueprint's `E_2 = ∪_{k₀} E_2(k₀)`):
each start `k₀ < T` has its own stopping time `τ k₀`. -/
theorem predict_union {τ : ℕ → Ω → ℕ}
    (D : ∀ k₀, PredictData F T (τ k₀) k₀ β μ Cβ CM) (hη : 0 < η) {r : ℝ} (hr1 : 1 ≤ r)
    (hr2 : r ≤ 2) {k : ℕ} (hk : 1 ≤ k) :
    F.prob (fun ω => ∃ k₀ ∈ range T, 384 * k * ((binCount η Cβ CM : ℝ) + 1) ^ 2 *
        ∑ t ∈ Ico k₀ (τ k₀ ω), μ t ω ^ (2 - r) * F.predQ (τ k₀) β μ r t ω +
          2 * (T : ℝ) ^ 2 * η ^ 2 < (∑ t ∈ Ico k₀ (τ k₀ ω), β t ω) ^ 2) ≤
      T * (((binCount η Cβ CM : ℝ) + 1) ^ 2 * (Nat.log 2 T + 1) * (1 / 2 : ℝ) ^ k) := by
  refine (prob_exists_le _ _).trans ?_
  refine (sum_le_sum fun k₀ _ => predict (D k₀) hη hr1 hr2 hk).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]

end FinFilt

end CriticalCounting.Walks.Prop31.Predict
