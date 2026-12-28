import CritFPTAS.LOPercLemmas

/-!
# loperc node A7 `relax_converges` (the relaxation method with rounding)

Frozen statement: `LOPercNodes.lean` (`CritFPTAS.LOPerc.relax_converges`, v0); design report
`formalization/reports/LOPERC-design.md` §3–§4.  `may_assume`: none.

Source: learner.md Lemma 7: "While `x_k ∉ Ω`, `‖x_{k+1} − c₀‖² ≤ ‖x_k − c₀‖² − ρ²/4`. Hence some
`x_k` with `k ≤ ⌈4R²/ρ²⌉` lies in `Ω`. *Proof.* **Margin.** … `c₀ − ρâ ∈ Ω`, so `⟨a, c₀ − ρâ⟩ ≥ b >
⟨a, x⟩`, which gives `⟨â, c₀ − x⟩ > ρ`. **One step.** … **Rounding.** By induction `‖x_k − c₀‖ ≤ R`.
Rounding adds at most `2Rζ + ζ² ≤ ρ²/8 + ρ²/8`."

## Proof

With `ℓ ∈ [ρ/2, 3ρ/2]` the step decreases the squared distance by `ℓ(2ρ − ℓ) ≥ 3ρ²/4`; rounding
costs `≤ 2Rζ + ζ² ≤ ρ²/4`; so `‖x_k − c₀‖² ≤ R² − kρ²/2` for every uncertified prefix, which is
negative at `k = K ≥ 4R²/ρ²`.
-/

namespace CritFPTAS.LOPerc.N

open scoped RealInnerProductSpace

/-- **[PROVED] A7.** (Statement verbatim from `LOPercNodes.lean`.) -/
theorem relax_converges {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] (Ω : Set X)
    (c₀ : X) {ρ R ζ : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R) (hζ0 : 0 ≤ ζ) (hζ : ζ ≤ ρ ^ 2 / (16 * R))
    (hball : Metric.closedBall c₀ ρ ⊆ Ω) (x : ℕ → X) (h0 : ‖x 0 - c₀‖ ≤ R) (K : ℕ)
    (hK : 4 * R ^ 2 / ρ ^ 2 ≤ K) (cert : ℕ → Prop)
    (hstep : ∀ k, ¬ cert k → ∃ a : X, (∀ y ∈ Ω, ⟪a, x k⟫ < ⟪a, y⟫) ∧
      ∃ ℓ : ℝ, ρ / 2 ≤ ℓ ∧ ℓ ≤ 3 * ρ / 2 ∧ ‖x (k + 1) - (x k + (ℓ / ‖a‖) • a)‖ ≤ ζ) :
    ∃ k < K, cert k := by
  by_contra hcon
  push_neg at hcon
  have hR : 0 < R := lt_of_lt_of_le hρ hρR
  have hc0 : c₀ ∈ Ω := hball (Metric.mem_closedBall_self hρ.le)
  -- rounding budget
  have hζR : 2 * ζ * R ≤ ρ ^ 2 / 8 := by
    have := mul_le_mul_of_nonneg_left hζ (by positivity : (0 : ℝ) ≤ 2 * R)
    have e : 2 * R * (ρ ^ 2 / (16 * R)) = ρ ^ 2 / 8 := by field_simp; ring
    nlinarith
  have hζρ : ζ ≤ ρ / 16 := by
    have h1 : ρ ^ 2 / (16 * R) ≤ ρ / 16 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hζ2 : ζ ^ 2 ≤ ρ ^ 2 / 8 := by nlinarith
  -- the invariant
  have key : ∀ k, k ≤ K → ‖x k - c₀‖ ^ 2 ≤ R ^ 2 - k * ρ ^ 2 / 2 := by
    intro k
    induction k with
    | zero =>
      intro _
      have := pow_le_pow_left₀ (norm_nonneg _) h0 2
      simpa using this
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      obtain ⟨a, hval, ℓ, hℓ1, hℓ2, hst⟩ := hstep k (hcon k (by omega))
      have ha : a ≠ 0 := by
        intro h
        have := hval c₀ hc0
        simp [h] at this
      have hna : 0 < ‖a‖ := norm_pos_iff.2 ha
      set D := ‖x k - c₀‖ with hDdef
      have hD0 : 0 ≤ D := norm_nonneg _
      have hD : D ≤ R := by
        have hk' : (0 : ℝ) ≤ (k : ℝ) * ρ ^ 2 / 2 := by positivity
        have : D ^ 2 ≤ R ^ 2 := by linarith
        exact (pow_le_pow_iff_left₀ hD0 hR.le two_ne_zero).1 this
      -- margin: ⟪a, c₀ - x k⟫ > ρ ‖a‖
      have hmar : ρ * ‖a‖ < ⟪a, c₀ - x k⟫ := by
        have hy : c₀ - (ρ / ‖a‖) • a ∈ Ω := by
          apply hball
          rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
            Real.norm_eq_abs, abs_of_pos (by positivity), div_mul_cancel₀ _ hna.ne']
        have h1 := hval _ hy
        rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq] at h1
        rw [inner_sub_right]
        have : ρ / ‖a‖ * ‖a‖ ^ 2 = ρ * ‖a‖ := by field_simp
        linarith
      -- one step
      have hℓpos : 0 < ℓ := by linarith
      have hla : 0 < ℓ / ‖a‖ := div_pos hℓpos hna
      set z := x k + (ℓ / ‖a‖) • a with hzdef
      have hz : ‖z - c₀‖ ^ 2 ≤ D ^ 2 - 3 * ρ ^ 2 / 4 := by
        have e : z - c₀ = (x k - c₀) + (ℓ / ‖a‖) • a := by rw [hzdef]; abel
        rw [e, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hla]
        have e2 : ⟪x k - c₀, a⟫ = -⟪a, c₀ - x k⟫ := by
          rw [real_inner_comm, ← inner_neg_right, neg_sub]
        rw [e2]
        have h4 : ℓ / ‖a‖ * (ρ * ‖a‖) ≤ ℓ / ‖a‖ * ⟪a, c₀ - x k⟫ :=
          mul_le_mul_of_nonneg_left hmar.le hla.le
        have e4 : ℓ / ‖a‖ * (ρ * ‖a‖) = ℓ * ρ := by field_simp
        have e3 : (ℓ / ‖a‖ * ‖a‖) ^ 2 = ℓ ^ 2 := by rw [div_mul_cancel₀ _ hna.ne']
        have hDsq : ‖x k - c₀‖ ^ 2 = D ^ 2 := rfl
        rw [e3, hDsq]
        have hq : ℓ ^ 2 - 2 * ℓ * ρ + 3 * ρ ^ 2 / 4 ≤ 0 := by nlinarith
        nlinarith
      have hzD : ‖z - c₀‖ ≤ R := by
        have : ‖z - c₀‖ ^ 2 ≤ R ^ 2 := by nlinarith
        exact (pow_le_pow_iff_left₀ (norm_nonneg _) hR.le two_ne_zero).1 this
      -- rounding
      have hr : ‖x (k + 1) - c₀‖ ≤ ‖z - c₀‖ + ζ := by
        calc ‖x (k + 1) - c₀‖ = ‖(x (k + 1) - z) + (z - c₀)‖ := by congr 1; abel
          _ ≤ ‖x (k + 1) - z‖ + ‖z - c₀‖ := norm_add_le _ _
          _ ≤ ζ + ‖z - c₀‖ := by linarith
          _ = ‖z - c₀‖ + ζ := add_comm _ _
      have hr2 : ‖x (k + 1) - c₀‖ ^ 2 ≤ (‖z - c₀‖ + ζ) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hr 2
      have hexp : (‖z - c₀‖ + ζ) ^ 2 ≤ ‖z - c₀‖ ^ 2 + ρ ^ 2 / 4 := by
        have : 2 * ζ * ‖z - c₀‖ ≤ 2 * ζ * R := by
          have := mul_le_mul_of_nonneg_left hzD (by positivity : (0 : ℝ) ≤ 2 * ζ)
          linarith
        nlinarith
      push_cast
      nlinarith
  have hK' := key K le_rfl
  have hKρ : 2 * R ^ 2 ≤ (K : ℝ) * ρ ^ 2 / 2 := by
    have h1 : 4 * R ^ 2 ≤ (K : ℝ) * ρ ^ 2 := by
      rw [div_le_iff₀ (by positivity)] at hK
      linarith
    linarith
  have := sq_nonneg ‖x K - c₀‖
  nlinarith

end CritFPTAS.LOPerc.N
