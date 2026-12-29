import CritFPTAS.AHSchedule
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# ahm2b node `r22_sum` (R22, V3 M10)

Frozen statement: `AHRDNodes.lean:150` (`CritFPTAS.AH.r22_sum`, unchanged since v0); design report
`formalization/reports/AHM2-design.md` §11.3–§11.4.  `may_assume`: none.

Source (`proof/readout.md:74–79`): "For some fixed `b>0` and arbitrarily small `ε'>0`, (R18) gives
`|c_{aGx}|/p_m ≤ C_{ε'} t₀ e^{−b(m−G)+ε'm} d^{−G}`. Use `m−G ≤ l+Ck` and choose small losses and `ξ`
before shrinking `t₀`."

Proof (real analysis only).  Constants: `ε₀ := min(ε'/4, δ/2)` with `δ := −log θ − b > 0`, and
`ξ₀ := 1 − e^{−ε'/8}`; both depend only on `(θ, b, ε')` (statement order).  Given `ε, ξ, Cε, Clen`:
`a := Cε e^{b·Clen}`, `r := θ e^{b+ε} < 1`, `t₂₂ := (2a+1)⁻¹`, `C₂₂ := 32 a (1−r)⁻¹ ξ⁻² / ε'`.
1. Pointwise, for `x = (k, l) ∈ S`: `(Cε t₀)^k e^{ε(m+l+G)} θ^l d^{−G} ≤ (a t₀)^k r^l e^{−b(m−G)+2εm} d^{−G}`
   (the exponent inequality is `b(G+l+Clen k−m) ≥ 0` (LENGTH) plus `ε(m−G) ≥ 0`).
2. `∑_{x∈S} u^k r^l ≤ 4u(1−r)⁻¹` for `0 ≤ u ≤ 1/2`, `k ≥ 1` (`u^k ≤ 2u 2^{−k}`; the sum over `S` is bounded
   by the sum over the product of its projections, then two geometric `tsum`s).
3. `p_m ≥ ξ² e^{−ε'm/4}/(2m)` since `(1−ξ)^{2m−2} ≥ (1−ξ)^{2m} ≥ e^{−ε'm/4}`; and
   `(ε'm/4) e^{2εm} ≤ e^{3ε'm/4}` (`Real.add_one_le_exp`, `2ε ≤ ε'/2`) absorbs the factor `2m`.

Reused: `CritFPTAS.AH.pm` (AHSchedule); Mathlib `Finset.subset_product`, `Finset.sum_product`,
`Finset.sum_mul_sum`, `Finset.sum_le_sum_of_subset_of_nonneg`, `Summable.sum_le_tsum`,
`summable_geometric_two`, `tsum_geometric_two`, `summable_geometric_of_lt_one`,
`tsum_geometric_of_lt_one`, `Real.add_one_le_exp`, `Real.exp_nat_mul`, `Real.exp_lt_one_iff`,
`pow_le_pow_left₀`, `pow_le_pow_of_le_one`.
-/

namespace CritFPTAS.AH.N

open Finset

/-- The double geometric sum over a finite set of shapes `(k, l)` with `k ≥ 1`:
`∑_{x∈S} u^k v^l ≤ 4u(1−v)⁻¹` for `0 ≤ u ≤ 1/2`, `0 ≤ v < 1`. -/
private theorem r22_sum_pair_geom {S : Finset (ℕ × ℕ)} {u v : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2)
    (hv0 : 0 ≤ v) (hv1 : v < 1) (hS : ∀ x ∈ S, 1 ≤ x.1) :
    ∑ x ∈ S, u ^ x.1 * v ^ x.2 ≤ 4 * u * (1 - v)⁻¹ := by
  classical
  have hk : ∀ k : ℕ, 1 ≤ k → u ^ k ≤ 2 * u * ((1 : ℝ) / 2) ^ k := by
    intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hj : u ^ j ≤ ((1 : ℝ) / 2) ^ j := pow_le_pow_left₀ hu0 hu j
    calc u ^ (j + 1) = u * u ^ j := by ring
      _ ≤ u * ((1 : ℝ) / 2) ^ j := mul_le_mul_of_nonneg_left hj hu0
      _ = 2 * u * ((1 : ℝ) / 2) ^ (j + 1) := by ring
  have hA : ∀ A : Finset ℕ, ∑ k ∈ A, ((1 : ℝ) / 2) ^ k ≤ 2 := by
    intro A
    exact (summable_geometric_two.sum_le_tsum A (fun _ _ => by positivity)).trans
      tsum_geometric_two.le
  have hB : ∀ B : Finset ℕ, ∑ l ∈ B, v ^ l ≤ (1 - v)⁻¹ := by
    intro B
    exact ((summable_geometric_of_lt_one hv0 hv1).sum_le_tsum B
      (fun _ _ => pow_nonneg hv0 _)).trans (tsum_geometric_of_lt_one hv0 hv1).le
  have h1v : 0 ≤ (1 - v)⁻¹ := inv_nonneg.mpr (by linarith)
  calc ∑ x ∈ S, u ^ x.1 * v ^ x.2
      ≤ ∑ x ∈ S, 2 * u * (((1 : ℝ) / 2) ^ x.1 * v ^ x.2) := by
        refine sum_le_sum fun x hx => ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hk _ (hS x hx)) (pow_nonneg hv0 _)
    _ = 2 * u * ∑ x ∈ S, ((1 : ℝ) / 2) ^ x.1 * v ^ x.2 := by rw [mul_sum]
    _ ≤ 2 * u * ∑ x ∈ S.image Prod.fst ×ˢ S.image Prod.snd, ((1 : ℝ) / 2) ^ x.1 * v ^ x.2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact sum_le_sum_of_subset_of_nonneg subset_product
          (fun _ _ _ => mul_nonneg (by positivity) (pow_nonneg hv0 _))
    _ = 2 * u * ((∑ k ∈ S.image Prod.fst, ((1 : ℝ) / 2) ^ k) * ∑ l ∈ S.image Prod.snd, v ^ l) := by
        rw [sum_product, sum_mul_sum]
    _ ≤ 2 * u * (2 * (1 - v)⁻¹) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul (hA _) (hB _) (sum_nonneg fun _ _ => pow_nonneg hv0 _) (by norm_num)
    _ = 4 * u * (1 - v)⁻¹ := by ring

/-- **(R22)** (`readout.md:74–79`: "For some fixed `b>0` and arbitrarily small `ε'>0`, (R18) gives
`|c_{aGx}|/p_m ≤ C_{ε'} t₀ e^{−b(m−G)+ε'm} d^{−G}`. Use `m−G ≤ l+Ck` and choose small losses and `ξ`
before shrinking `t₀`"; V3 M10): for `0 < b < −log θ` and every `ε' > 0`, the sum of the (R18)
bounds at a fixed gap `G` over shapes obeying LENGTH, divided by `p_m`, is
`≤ C₂₂ t₀ e^{−b(m−G)+ε'm} d^{−G}`.  (Statement verbatim from `AHRDNodes.lean:150`.) -/
theorem r22_sum {d : ℕ} (hd : 2 ≤ d) {θ b ε' : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (hb : 0 < b)
    (hbθ : b < -Real.log θ) (hε' : 0 < ε') :
    ∃ ε₀ ξ₀ : ℝ, 0 < ε₀ ∧ 0 < ξ₀ ∧ ξ₀ < 1 ∧
      ∀ ε ξ Cε : ℝ, 0 < ε → ε ≤ ε₀ → 0 < ξ → ξ ≤ ξ₀ → 0 ≤ Cε → ∀ Clen : ℕ,
        ∃ C₂₂ t₂₂ : ℝ, 0 ≤ C₂₂ ∧ 0 < t₂₂ ∧ ∀ t₀ : ℝ, 0 < t₀ → t₀ ≤ t₂₂ →
          ∀ mm G : ℕ, 1 ≤ mm → G ≤ mm →
          ∀ S : Finset (ℕ × ℕ), (∀ x ∈ S, 1 ≤ x.1 ∧ mm ≤ G + x.2 + Clen * x.1) →
            (∑ x ∈ S, (Cε * t₀) ^ x.1 * Real.exp (ε * ((mm : ℝ) + x.2 + G)) * θ ^ x.2 *
              ((d : ℝ) ^ G)⁻¹) / pm ξ mm ≤
              C₂₂ * t₀ * Real.exp (-b * ((mm : ℝ) - G) + ε' * mm) * ((d : ℝ) ^ G)⁻¹ := by
  have hδ0 : 0 < -Real.log θ - b := by linarith
  have hexp8 : Real.exp (-(ε' / 8)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  refine ⟨min (ε' / 4) ((-Real.log θ - b) / 2), 1 - Real.exp (-(ε' / 8)),
    lt_min (by linarith) (by linarith), by linarith, by linarith [Real.exp_pos (-(ε' / 8))], ?_⟩
  intro ε ξ Cε hε hεε₀ hξ hξξ₀ hCε Clen
  have hε4 : ε ≤ ε' / 4 := le_trans hεε₀ (min_le_left _ _)
  have hεδ : ε ≤ (-Real.log θ - b) / 2 := le_trans hεε₀ (min_le_right _ _)
  have ha0 : 0 ≤ Cε * Real.exp (b * Clen) := mul_nonneg hCε (Real.exp_pos _).le
  have hr0 : 0 ≤ θ * Real.exp (b + ε) := mul_nonneg hθ.le (Real.exp_pos _).le
  have hr1 : θ * Real.exp (b + ε) < 1 := by
    have : θ * Real.exp (b + ε) = Real.exp (Real.log θ + (b + ε)) := by
      rw [Real.exp_add (Real.log θ), Real.exp_log hθ]
    rw [this]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have h1r : 0 < 1 - θ * Real.exp (b + ε) := by linarith
  refine ⟨32 * (Cε * Real.exp (b * Clen)) * (1 - θ * Real.exp (b + ε))⁻¹ * (ξ ^ 2)⁻¹ / ε',
    (2 * (Cε * Real.exp (b * Clen)) + 1)⁻¹, by positivity, by positivity, ?_⟩
  intro t₀ ht₀ ht₀₂ mm G hmm hG S hS
  -- abbreviations (kept as equations, so that `positivity` still sees the expressions)
  obtain ⟨a, ha⟩ : ∃ a, a = Cε * Real.exp (b * Clen) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = θ * Real.exp (b + ε) := ⟨_, rfl⟩
  rw [← ha] at ha0 ht₀₂ ⊢
  rw [← hr] at hr0 hr1 h1r ⊢
  have hu0 : 0 ≤ a * t₀ := mul_nonneg ha0 ht₀.le
  have hu : a * t₀ ≤ 1 / 2 := by
    have h2a : 0 < 2 * a + 1 := by linarith
    have h := mul_le_mul_of_nonneg_left ht₀₂ h2a.le
    rw [mul_inv_cancel₀ h2a.ne'] at h
    nlinarith
  have hmmR : (1 : ℝ) ≤ mm := by exact_mod_cast hmm
  have hGR : (G : ℝ) ≤ mm := by exact_mod_cast hG
  have hdG : 0 ≤ ((d : ℝ) ^ G)⁻¹ := by positivity
  -- Step 1: the pointwise bound
  have hpt : ∀ x ∈ S, (Cε * t₀) ^ x.1 * Real.exp (ε * ((mm : ℝ) + x.2 + G)) * θ ^ x.2 *
      ((d : ℝ) ^ G)⁻¹ ≤ (a * t₀) ^ x.1 * r ^ x.2 *
        (Real.exp (-b * ((mm : ℝ) - G) + 2 * ε * mm) * ((d : ℝ) ^ G)⁻¹) := by
    intro x hx
    obtain ⟨-, hlen⟩ := hS x hx
    have hlenR : (mm : ℝ) ≤ G + x.2 + Clen * x.1 := by exact_mod_cast hlen
    have hP : 0 ≤ (Cε * t₀) ^ x.1 * θ ^ x.2 * ((d : ℝ) ^ G)⁻¹ := by positivity
    have hexp : ε * ((mm : ℝ) + x.2 + G) ≤
        x.1 * (b * Clen) + x.2 * (b + ε) + (-b * ((mm : ℝ) - G) + 2 * ε * mm) := by
      nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hlenR), mul_nonneg hε.le (sub_nonneg.mpr hGR)]
    calc (Cε * t₀) ^ x.1 * Real.exp (ε * ((mm : ℝ) + x.2 + G)) * θ ^ x.2 * ((d : ℝ) ^ G)⁻¹
        = ((Cε * t₀) ^ x.1 * θ ^ x.2 * ((d : ℝ) ^ G)⁻¹) *
            Real.exp (ε * ((mm : ℝ) + x.2 + G)) := by ring
      _ ≤ ((Cε * t₀) ^ x.1 * θ ^ x.2 * ((d : ℝ) ^ G)⁻¹) * Real.exp
            (x.1 * (b * Clen) + x.2 * (b + ε) + (-b * ((mm : ℝ) - G) + 2 * ε * mm)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hP
      _ = (a * t₀) ^ x.1 * r ^ x.2 *
            (Real.exp (-b * ((mm : ℝ) - G) + 2 * ε * mm) * ((d : ℝ) ^ G)⁻¹) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, ha, hr]
          ring
  -- Step 2: the sum
  have hX : ∑ x ∈ S, (Cε * t₀) ^ x.1 * Real.exp (ε * ((mm : ℝ) + x.2 + G)) * θ ^ x.2 *
      ((d : ℝ) ^ G)⁻¹ ≤ (4 * (a * t₀) * (1 - r)⁻¹ * ((d : ℝ) ^ G)⁻¹) *
        Real.exp (-b * ((mm : ℝ) - G) + 2 * ε * mm) := by
    calc _ ≤ ∑ x ∈ S, (a * t₀) ^ x.1 * r ^ x.2 *
          (Real.exp (-b * ((mm : ℝ) - G) + 2 * ε * mm) * ((d : ℝ) ^ G)⁻¹) := sum_le_sum hpt
      _ = (∑ x ∈ S, (a * t₀) ^ x.1 * r ^ x.2) *
          (Real.exp (-b * ((mm : ℝ) - G) + 2 * ε * mm) * ((d : ℝ) ^ G)⁻¹) := by rw [sum_mul]
      _ ≤ (4 * (a * t₀) * (1 - r)⁻¹) *
          (Real.exp (-b * ((mm : ℝ) - G) + 2 * ε * mm) * ((d : ℝ) ^ G)⁻¹) :=
          mul_le_mul_of_nonneg_right (r22_sum_pair_geom hu0 hu hr0 hr1 fun x hx => (hS x hx).1)
            (by positivity)
      _ = _ := by ring
  have hXnn : 0 ≤ ∑ x ∈ S, (Cε * t₀) ^ x.1 * Real.exp (ε * ((mm : ℝ) + x.2 + G)) * θ ^ x.2 *
      ((d : ℝ) ^ G)⁻¹ := sum_nonneg fun x _ => by positivity
  -- Step 3: the lower bound on `p_m`
  have h1ξ : Real.exp (-(ε' / 8)) ≤ 1 - ξ := by linarith
  have hξ1 : 0 < 1 - ξ := lt_of_lt_of_le (Real.exp_pos _) h1ξ
  have hpmL : ξ ^ 2 * Real.exp (-(ε' * mm / 4)) / (2 * mm) ≤ pm ξ mm := by
    unfold pm
    have hE : Real.exp (-(ε' * mm / 4)) = Real.exp (-(ε' / 8)) ^ (2 * mm) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have h1 : Real.exp (-(ε' / 8)) ^ (2 * mm) ≤ (1 - ξ) ^ (2 * mm) :=
      pow_le_pow_left₀ (Real.exp_pos _).le h1ξ _
    have h2 : (1 - ξ) ^ (2 * mm) ≤ (1 - ξ) ^ (2 * mm - 2) :=
      pow_le_pow_of_le_one hξ1.le (by linarith) (by omega)
    rw [hE]
    gcongr
    exact h1.trans h2
  have hLpos : 0 < ξ ^ 2 * Real.exp (-(ε' * mm / 4)) / (2 * mm) := by positivity
  have hpmpos : 0 < pm ξ mm := lt_of_lt_of_le hLpos hpmL
  -- Step 4: absorbing `2m`
  have hy : ε' * mm / 4 ≤ Real.exp (3 * ε' * mm / 4 - 2 * ε * mm) := by
    have h := Real.add_one_le_exp (3 * ε' * mm / 4 - 2 * ε * mm)
    have h' : ε * mm ≤ ε' / 4 * mm := mul_le_mul_of_nonneg_right hε4 (by linarith)
    nlinarith
  have hE0 : Real.exp (-b * ((mm : ℝ) - G) + 2 * ε * mm) ≤
      4 / (ε' * mm) * (Real.exp (-b * ((mm : ℝ) - G) + ε' * mm) * Real.exp (-(ε' * mm / 4))) := by
    have h12 : Real.exp (-b * ((mm : ℝ) - G) + ε' * mm) * Real.exp (-(ε' * mm / 4)) =
        Real.exp (-b * ((mm : ℝ) - G) + 2 * ε * mm) * Real.exp (3 * ε' * mm / 4 - 2 * ε * mm) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [h12]
    have hmm0 : (mm : ℝ) ≠ 0 := by linarith
    calc Real.exp (-b * ((mm : ℝ) - G) + 2 * ε * mm)
        = 4 / (ε' * mm) * (Real.exp (-b * ((mm : ℝ) - G) + 2 * ε * mm) * (ε' * mm / 4)) := by
          field_simp
      _ ≤ 4 / (ε' * mm) * (Real.exp (-b * ((mm : ℝ) - G) + 2 * ε * mm) *
            Real.exp (3 * ε' * mm / 4 - 2 * ε * mm)) := by
          gcongr
  -- Step 5: assembly
  rw [div_le_iff₀ hpmpos]
  have hRHS : 0 ≤ 32 * a * (1 - r)⁻¹ * (ξ ^ 2)⁻¹ / ε' * t₀ *
      Real.exp (-b * ((mm : ℝ) - G) + ε' * mm) * ((d : ℝ) ^ G)⁻¹ := by
    have : 0 ≤ (1 - r)⁻¹ := inv_nonneg.mpr h1r.le
    positivity
  have hmm0 : (mm : ℝ) ≠ 0 := by linarith
  have hξ0 : ξ ≠ 0 := hξ.ne'
  have hε'0 : ε' ≠ 0 := hε'.ne'
  calc _ ≤ (4 * (a * t₀) * (1 - r)⁻¹ * ((d : ℝ) ^ G)⁻¹) *
        Real.exp (-b * ((mm : ℝ) - G) + 2 * ε * mm) := hX
    _ ≤ (4 * (a * t₀) * (1 - r)⁻¹ * ((d : ℝ) ^ G)⁻¹) *
        (4 / (ε' * mm) * (Real.exp (-b * ((mm : ℝ) - G) + ε' * mm) *
          Real.exp (-(ε' * mm / 4)))) := by
        have : 0 ≤ (1 - r)⁻¹ := inv_nonneg.mpr h1r.le
        exact mul_le_mul_of_nonneg_left hE0 (by positivity)
    _ = 32 * a * (1 - r)⁻¹ * (ξ ^ 2)⁻¹ / ε' * t₀ *
          Real.exp (-b * ((mm : ℝ) - G) + ε' * mm) * ((d : ℝ) ^ G)⁻¹ *
        (ξ ^ 2 * Real.exp (-(ε' * mm / 4)) / (2 * mm)) := by
        field_simp
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpmL hRHS

/-- The node theorem under the name requested by the round-2 prover task (`r22_sum_proof`); its
type is verbatim the frozen statement `CritFPTAS.AH.r22_sum` (`AHRDNodes.lean:150`). -/
theorem r22_sum_proof {d : ℕ} (hd : 2 ≤ d) {θ b ε' : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (hb : 0 < b)
    (hbθ : b < -Real.log θ) (hε' : 0 < ε') :
    ∃ ε₀ ξ₀ : ℝ, 0 < ε₀ ∧ 0 < ξ₀ ∧ ξ₀ < 1 ∧
      ∀ ε ξ Cε : ℝ, 0 < ε → ε ≤ ε₀ → 0 < ξ → ξ ≤ ξ₀ → 0 ≤ Cε → ∀ Clen : ℕ,
        ∃ C₂₂ t₂₂ : ℝ, 0 ≤ C₂₂ ∧ 0 < t₂₂ ∧ ∀ t₀ : ℝ, 0 < t₀ → t₀ ≤ t₂₂ →
          ∀ mm G : ℕ, 1 ≤ mm → G ≤ mm →
          ∀ S : Finset (ℕ × ℕ), (∀ x ∈ S, 1 ≤ x.1 ∧ mm ≤ G + x.2 + Clen * x.1) →
            (∑ x ∈ S, (Cε * t₀) ^ x.1 * Real.exp (ε * ((mm : ℝ) + x.2 + G)) * θ ^ x.2 *
              ((d : ℝ) ^ G)⁻¹) / pm ξ mm ≤
              C₂₂ * t₀ * Real.exp (-b * ((mm : ℝ) - G) + ε' * mm) * ((d : ℝ) ^ G)⁻¹ :=
  r22_sum hd hθ hθ1 hb hbθ hε'

end CritFPTAS.AH.N
