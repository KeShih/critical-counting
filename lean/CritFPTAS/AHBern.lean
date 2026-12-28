import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Taylor
import CritFPTAS.AHFourierCoef

/-!
# APPROXHYP M1, node V7: the complex Bernoulli coupling (V7)

Design: `formalization/reports/APPROXHYP-design.md` §2.6 (V7, scope G), `reports/V4-interpolation.md`
F7 (verified there numerically; weights positive for `|ζ − s| ≤ ε^D/(8D)`). Log: §6.7.

Source (verbatim), `proof/pivots.md:61–72`:

> For `s∈[0,1]`, any integer `D≥1` and `0<ε<1/2`, a Bernoulli bit `b` of parameter `s` can be coupled
> to a complex variable `b̃` satisfying
> `|b̃−b|≤ε`, `E Q(b̃)=(1−ζ)Q(0)+ζQ(1)` (`deg Q≤D`) (V7)
> when `|ζ−s|≤c(D,ε)`. Use the more likely value `v_*` with probability `a≥1/2`. Leave the other
> value unchanged. On `b=v_*` take `b̃=v_*+εe^{iφ}`, with probabilities proportional to
> `1+2Re Σ_{h=1}^D (ζ−s)((1−v_*)^h−(−v_*)^h)/(aε^h) e^{−ihφ}` on the `2D+1` equally spaced phases.
> These weights have mean one and are positive in a fixed small disk. Evaluating moments around `v_*`
> proves (V7). Use independent pairs at all positions.

## Statement

A coupling is a finite probability law (nonnegative real weights `wt`) on pairs `(b, b̃)`: the
marginal of `b` is Bernoulli(`s`), `|b̃ − b| ≤ ε` on the support, and every complex polynomial of
degree `≤ D` has `E Q(b̃) = (1−ζ)Q(0) + ζQ(1)`.  The radius `c(D, ε) > 0` is chosen before `s` and
`ζ`, as in the source.  Graph-free (scope G); used only inside the proof of (V6) (node SC-V6), which
is an input (hypothesis) of M1, so M1 does not consume `v7_coupling`.

Main statement (frozen): `v7_coupling`.

Proof (round 1, design §6.7.2): the explicit witness of `pivots.md:67–71` on `2D+2` points, with
`c = ε^D/(8D)`: the phases are the `(2D+1)`-th roots of unity `AHFourierCoef.circPt`, whose
orthogonality is `AHFourierCoef.sum_circ_inv_pow_mul_pow` (with `r = 1`; `k+h ≤ 2D < 2D+1`), and
the moments are read off the Taylor expansion `Polynomial.taylor` at `v_*` (`taylor_eval`,
`taylor_coeff_zero`, `natDegree_taylor`, `eval_eq_sum_range'`).  Helpers (proved):
`sum_circPt_pow`, `sum_circPt_inv_pow_mul_pow`, `conj_inv_circPt`, `phase_average`.
-/

namespace CritFPTAS.AH

open Polynomial Finset

/-- Orthogonality, one power. -/
theorem sum_circPt_pow {M k : ℕ} (hk : k < M) :
    ∑ j : Fin M, circPt M j ^ k = if k = 0 then (M : ℂ) else 0 := by
  have h := sum_circ_inv_pow_mul_pow (N := M) (1 : ℂ) one_ne_zero hk (by omega : 0 < M)
  simpa using h

/-- Orthogonality, inverse power against power. -/
theorem sum_circPt_inv_pow_mul_pow {M h k : ℕ} (hh : h < M) (hk : k < M) :
    ∑ j : Fin M, (circPt M j)⁻¹ ^ h * circPt M j ^ k = if k = h then (M : ℂ) else 0 := by
  have e := sum_circ_inv_pow_mul_pow (N := M) (1 : ℂ) one_ne_zero hk hh
  simpa using e

theorem conj_inv_circPt (M j : ℕ) : (starRingEnd ℂ) (circPt M j)⁻¹ = circPt M j := by
  have hn := norm_circPt M j
  have h0 : circPt M j ≠ 0 := by intro h; rw [h, norm_zero] at hn; exact zero_ne_one hn
  have hc : circPt M j * (starRingEnd ℂ) (circPt M j) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; simp
  rw [map_inv₀, eq_inv_of_mul_eq_one_right hc, inv_inv]

/-- **The phase average** (`pivots.md:67–71`): on the `M = 2D+1` phases, the weight
`1 + Σ_{h=1}^D (A_h e^{−ihφ} + conj(A_h) e^{ihφ})` against `Σ_{k≤D} T_k (ε e^{iφ})^k`
averages to `T_0 + Σ_{h=1}^D A_h T_h ε^h`. -/
theorem phase_average (D : ℕ) (A T : ℕ → ℂ) (ε : ℂ) :
    ∑ j : Fin (2 * D + 1),
        (1 + ∑ h ∈ Icc 1 D, (A h * (circPt (2 * D + 1) j)⁻¹ ^ h +
          (starRingEnd ℂ) (A h) * circPt (2 * D + 1) j ^ h)) *
        ∑ k ∈ range (D + 1), T k * (ε * circPt (2 * D + 1) j) ^ k =
      (2 * D + 1 : ℕ) * (T 0 + ∑ h ∈ Icc 1 D, A h * T h * ε ^ h) := by
  set M := 2 * D + 1 with hM
  have hk : ∀ k ∈ range (D + 1), k < M := fun k hk => by
    have := Finset.mem_range.1 hk; omega
  have hh : ∀ h ∈ Icc 1 D, h < M := fun h hh => by
    have := (Finset.mem_Icc.1 hh).2; omega
  have hpt : ∀ j : Fin M, (1 + ∑ h ∈ Icc 1 D, (A h * (circPt M j)⁻¹ ^ h +
        (starRingEnd ℂ) (A h) * circPt M j ^ h)) * ∑ k ∈ range (D + 1), T k * (ε * circPt M j) ^ k =
      ∑ k ∈ range (D + 1), T k * ε ^ k * circPt M j ^ k +
        ∑ h ∈ Icc 1 D, ∑ k ∈ range (D + 1), A h * T k * ε ^ k * ((circPt M j)⁻¹ ^ h * circPt M j ^ k) +
        ∑ h ∈ Icc 1 D, ∑ k ∈ range (D + 1),
          (starRingEnd ℂ) (A h) * T k * ε ^ k * (circPt M j ^ h * circPt M j ^ k) := by
    intro j
    rw [add_mul, one_mul, Finset.sum_mul, add_assoc]
    congr 1
    · exact Finset.sum_congr rfl fun k _ => by ring
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [add_mul, Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun k _ => by ring
  rw [Finset.sum_congr rfl fun j _ => hpt j, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have p1 : ∑ j : Fin M, ∑ k ∈ range (D + 1), T k * ε ^ k * circPt M j ^ k = M * T 0 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_congr rfl fun k hk' => by rw [sum_circPt_pow (hk k hk')]]
    simp [mul_comm]
  have p2 : ∑ j : Fin M, ∑ h ∈ Icc 1 D, ∑ k ∈ range (D + 1),
      A h * T k * ε ^ k * ((circPt M j)⁻¹ ^ h * circPt M j ^ k) =
        M * ∑ h ∈ Icc 1 D, A h * T h * ε ^ h := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h hh' => ?_
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_congr rfl fun k hk' => by rw [sum_circPt_inv_pow_mul_pow (hh h hh') (hk k hk')]]
    have hmem : h ∈ range (D + 1) := Finset.mem_range.2 (by have := (Finset.mem_Icc.1 hh').2; omega)
    simp [hmem]
    ring
  have p3 : ∑ j : Fin M, ∑ h ∈ Icc 1 D, ∑ k ∈ range (D + 1),
      (starRingEnd ℂ) (A h) * T k * ε ^ k * (circPt M j ^ h * circPt M j ^ k) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun h hh' => ?_
    rw [Finset.sum_comm]
    simp_rw [← pow_add, ← Finset.mul_sum]
    refine Finset.sum_eq_zero fun k hk' => ?_
    have h1 : 1 ≤ h := (Finset.mem_Icc.1 hh').1
    have h2 : h + k < M := by
      have := (Finset.mem_Icc.1 hh').2; have := Finset.mem_range.1 hk'; omega
    rw [sum_circPt_pow h2, if_neg (by omega), mul_zero]
  rw [p1, p2, p3]
  ring

/-- **(V7)** (`pivots.md:61–72`): for `D ≥ 1` and `0 < ε < 1/2` there is `c(D, ε) > 0` such that
for every `s ∈ [0,1]` and every complex `ζ` with `|ζ − s| ≤ c`, a Bernoulli(`s`) bit `b` can be
coupled to a complex `b̃` with `|b̃ − b| ≤ ε` and `E Q(b̃) = (1−ζ) Q(0) + ζ Q(1)` for `deg Q ≤ D`. -/
theorem v7_coupling (D : ℕ) (hD : 1 ≤ D) (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ ζ : ℂ, ‖ζ - (s : ℂ)‖ ≤ c →
      ∃ (N : ℕ) (wt : Fin N → ℝ) (b : Fin N → Bool) (bt : Fin N → ℂ),
        (∀ i, 0 ≤ wt i) ∧ (∑ i, wt i = 1) ∧ (∑ i, (if b i then wt i else 0) = s) ∧
        (∀ i, ‖bt i - (if b i then (1 : ℂ) else 0)‖ ≤ ε) ∧
        ∀ Q : Polynomial ℂ, Q.natDegree ≤ D →
          ∑ i, (wt i : ℂ) * Q.eval (bt i) = (1 - ζ) * Q.eval 0 + ζ * Q.eval 1 := by
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  refine ⟨ε ^ D / (8 * D), by positivity, fun s hs0 hs1 ζ hζ => ?_⟩
  set M := 2 * D + 1 with hM
  have hM0 : (0 : ℝ) < (M : ℝ) := by positivity
  -- the more likely value `v_*` and its probability `a ≥ 1/2`
  obtain ⟨vs, hvs2⟩ : ∃ vs : Bool, 1 / 2 ≤ (if vs then s else 1 - s) := by
    by_cases h : 1 / 2 ≤ s
    · exact ⟨true, by simpa using h⟩
    · exact ⟨false, by simp only [Bool.false_eq_true, if_false]; linarith⟩
  set v : ℝ := if vs then 1 else 0 with hv
  set a : ℝ := if vs then s else 1 - s with ha
  have ha2 : 1 / 2 ≤ a := hvs2
  have ha1 : a ≤ 1 := by
    rw [ha]; split_ifs <;> linarith
  have ha0 : 0 < a := by linarith
  set cv : ℕ → ℝ := fun h => (1 - v) ^ h - (-v) ^ h with hcv
  have hcv1 : ∀ h, 1 ≤ h → |cv h| ≤ 1 := by
    intro h h1
    rw [hcv, hv]
    split_ifs
    · simp [abs_neg, abs_pow, zero_pow (by omega : h ≠ 0)]
    · simp [zero_pow (by omega : h ≠ 0)]
  set A : ℕ → ℂ := fun h => (ζ - s) * ((cv h / (a * ε ^ h) : ℝ) : ℂ) with hA
  have hAn : ∀ h ∈ Icc 1 D, ‖A h‖ ≤ 1 / (4 * D) := by
    intro h hh
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hh
    have hεh : ε ^ D ≤ ε ^ h := pow_le_pow_of_le_one hε.le (by linarith) h2
    have hεD : 0 < ε ^ D := pow_pos hε D
    have hden : (1 / 2) * ε ^ D ≤ a * ε ^ h := by
      calc (1 / 2) * ε ^ D ≤ a * ε ^ D := by gcongr
        _ ≤ a * ε ^ h := by gcongr
    rw [hA, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (by positivity : 0 < a * ε ^ h)]
    calc ‖ζ - (s : ℂ)‖ * (|cv h| / (a * ε ^ h)) ≤ (ε ^ D / (8 * D)) * (1 / ((1 / 2) * ε ^ D)) := by
          gcongr
          exact hcv1 h h1
      _ = 1 / (4 * D) := by field_simp; ring
  set z : Fin M → ℂ := fun j => ∑ h ∈ Icc 1 D, A h * (circPt M j)⁻¹ ^ h with hz
  set W : Fin M → ℝ := fun j => 1 + 2 * (z j).re with hW
  have hWc : ∀ j, (W j : ℂ) = 1 + ∑ h ∈ Icc 1 D,
      (A h * (circPt M j)⁻¹ ^ h + (starRingEnd ℂ) (A h) * circPt M j ^ h) := by
    intro j
    rw [Finset.sum_add_distrib, ← add_assoc]
    have hc : (starRingEnd ℂ) (z j) = ∑ h ∈ Icc 1 D, (starRingEnd ℂ) (A h) * circPt M j ^ h := by
      rw [hz, map_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [map_mul, map_pow, conj_inv_circPt]
    rw [← hc, add_assoc, Complex.add_conj, hW]
    push_cast; ring
  have hWpos : ∀ j, 0 ≤ W j := by
    intro j
    have hzn : ‖z j‖ ≤ 1 / 4 := by
      calc ‖z j‖ ≤ ∑ h ∈ Icc 1 D, ‖A h * (circPt M j)⁻¹ ^ h‖ := norm_sum_le _ _
        _ = ∑ h ∈ Icc 1 D, ‖A h‖ := by
            refine Finset.sum_congr rfl fun h _ => ?_
            rw [norm_mul, norm_pow, norm_inv, norm_circPt, inv_one, one_pow, mul_one]
        _ ≤ ∑ h ∈ Icc 1 D, 1 / (4 * (D : ℝ)) := Finset.sum_le_sum hAn
        _ = 1 / 4 := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
            field_simp
    have := Complex.abs_re_le_norm (z j)
    have := neg_abs_le (z j).re
    simp only [hW]
    linarith
  -- the moment identity
  set v' : ℂ := if !vs then 1 else 0 with hv'
  have hmom : ∀ Q : Polynomial ℂ, Q.natDegree ≤ D →
      ∑ j : Fin M, ((a / M * W j : ℝ) : ℂ) * Q.eval ((v : ℂ) + ε * circPt M j) +
        ((1 - a : ℝ) : ℂ) * Q.eval v' = (1 - ζ) * Q.eval 0 + ζ * Q.eval 1 := by
    intro Q hQ
    set T : ℕ → ℂ := fun k => (Polynomial.taylor (v : ℂ) Q).coeff k with hT
    have hdeg : (Polynomial.taylor (v : ℂ) Q).natDegree < D + 1 := by
      rw [Polynomial.natDegree_taylor]; omega
    have hev : ∀ x : ℂ, Q.eval x = ∑ k ∈ range (D + 1), T k * (x - v) ^ k := by
      intro x
      have := Polynomial.taylor_eval (v : ℂ) Q (x - v)
      rw [sub_add_cancel] at this
      rw [← this, Polynomial.eval_eq_sum_range' hdeg]
    have hsplit : ∀ f : ℕ → ℂ, ∑ k ∈ range (D + 1), f k = f 0 + ∑ k ∈ Icc 1 D, f k := by
      intro f
      have : range (D + 1) = insert 0 (Icc 1 D) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [this, Finset.sum_insert (by simp)]
    have hsum : ∑ j : Fin M, ((a / M * W j : ℝ) : ℂ) * Q.eval ((v : ℂ) + ε * circPt M j) =
        (a : ℂ) * (T 0 + ∑ h ∈ Icc 1 D, A h * T h * (ε : ℂ) ^ h) := by
      have e1 : ∀ j : Fin M, ((a / M * W j : ℝ) : ℂ) * Q.eval ((v : ℂ) + ε * circPt M j) =
          ((a / M : ℝ) : ℂ) * ((1 + ∑ h ∈ Icc 1 D, (A h * (circPt M j)⁻¹ ^ h +
            (starRingEnd ℂ) (A h) * circPt M j ^ h)) *
            ∑ k ∈ range (D + 1), T k * ((ε : ℂ) * circPt M j) ^ k) := by
        intro j
        rw [hev, ← hWc j]
        simp only [add_sub_cancel_left]
        push_cast; ring
      rw [Finset.sum_congr rfl fun j _ => e1 j, ← Finset.mul_sum, phase_average D A T (ε : ℂ)]
      have : ((2 * D + 1 : ℕ) : ℂ) = (M : ℂ) := by rw [hM]
      rw [this]
      have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM0.ne'
      push_cast
      field_simp
    have hT0 : T 0 = Q.eval (v : ℂ) := by simp only [hT, Polynomial.taylor_coeff_zero]
    have hAT : ∀ h ∈ Icc 1 D, (a : ℂ) * (A h * T h * (ε : ℂ) ^ h) = (ζ - s) * (cv h * T h) := by
      intro h _
      rw [hA]
      have hεh : (ε : ℂ) ^ h ≠ 0 := pow_ne_zero _ (by exact_mod_cast hε.ne')
      have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
      push_cast
      field_simp
    have hdiff : Q.eval 1 - Q.eval 0 = ∑ h ∈ Icc 1 D, (cv h : ℂ) * T h := by
      rw [hev 1, hev 0, ← Finset.sum_sub_distrib, hsplit]
      simp only [pow_zero, sub_self, zero_add]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [hcv]; push_cast; ring
    rw [hsum, mul_add, Finset.mul_sum, Finset.sum_congr rfl hAT, ← Finset.mul_sum, ← hdiff, hT0]
    rw [hv', ha, hv]
    cases vs <;> simp <;> ring
  -- assemble the coupling on `M + 1` points
  refine ⟨M + 1, Fin.snoc (α := fun _ => ℝ) (fun j : Fin M => a / M * W j) (1 - a),
    Fin.snoc (α := fun _ => Bool) (fun _ : Fin M => vs) (!vs),
    Fin.snoc (α := fun _ => ℂ) (fun j : Fin M => (v : ℂ) + ε * circPt M j) v', ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]; linarith
    · simp only [Fin.snoc_castSucc]; exact mul_nonneg (by positivity) (hWpos j)
  · have h1 := hmom 1 (by simp)
    simp only [Polynomial.eval_one, mul_one] at h1
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have : ((∑ j : Fin M, a / M * W j + (1 - a) : ℝ) : ℂ) = 1 := by
      push_cast at h1 ⊢; linear_combination h1
    exact_mod_cast this
  · have h1 := hmom 1 (by simp)
    simp only [Polynomial.eval_one, mul_one] at h1
    have hw : ∑ j : Fin M, a / M * W j = a := by
      have : ((∑ j : Fin M, a / M * W j : ℝ) : ℂ) = a := by
        push_cast at h1 ⊢; linear_combination h1
      exact_mod_cast this
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [ha] at hw ⊢
    cases vs
    · simp at hw ⊢
    · simp at hw ⊢; linarith
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last, hv']
      cases vs <;> simp [hε.le]
    · simp only [Fin.snoc_castSucc, hv]
      cases vs <;> simp [norm_circPt, abs_of_pos hε]
  · intro Q hQ
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    exact hmom Q hQ

end CritFPTAS.AH
