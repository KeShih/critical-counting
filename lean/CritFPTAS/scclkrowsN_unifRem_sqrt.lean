import CritFPTAS.SCClkRowsDefsStmt

/-!
# scclkrows node `unifRem_sqrt` ([SQRT-NORM], v1, review P7)

Frozen statement: `SCClkRowsNodes.lean:88` (`CritFPTAS.SCClkRows.N.unifRem_sqrt`); signature copied
from `frozen/scclkrows/plan/PlanSigs.lean`; design report `formalization/reports/SCCLKROWS-design.md`
§10 (C5), §11. `may_assume`: none. Node-file convention (report §11.2): namespace
`CritFPTAS.SCClkRows.NP`, main theorem `NP.unifRem_sqrt`; `NP.unifRem_sqrt_proof` is the same
theorem under the name requested by the prover task; helpers prefixed `unifRem_sqrt_`.

Source (exterior.tex §`forecast`): "Both norms satisfy `‖√(YY')‖ ≤ √(‖Y‖‖Y'‖)` for nonnegative
arguments by Cauchy–Schwarz"; clocks.md §8: "`‖√(AB)‖_* ≤ √(‖A‖_*‖B‖_*)` by conditional
Cauchy–Schwarz over times and future outcomes".

## Proof

Induction on the remaining horizon `k` (generalising the prefix), the pointwise claim
`remSum(√(aa')) k t w ≤ √(remSum a k t w · remSum a' k t w)` (`unifRem_sqrt_remSum`):

* `k = 0`: both sides are `0`;
* `k + 1`, dead row: the left side is `0`;
* `k + 1`, live row: `√(a a') + avgL(R_k ∘ ext w) ≤ √(a a') + avgL √(A_k A'_k)` (induction,
  `om_avgL_mono`) `≤ √(a a') + √(avgL A_k · avgL A'_k)` (Cauchy–Schwarz over letters,
  `unifRem_sqrt_avgL`, from `Real.sum_sqrt_mul_sqrt_le`) `≤ √((a + avgL A_k)(a' + avgL A'_k))`
  (two-term Cauchy–Schwarz, `unifRem_sqrt_two`, again from `Real.sum_sqrt_mul_sqrt_le` on `Fin 2`).

Then `√(A A') ≤ √(K K')` from `0 ≤ A ≤ K`, `0 ≤ A' ≤ K'` (`om_remSum_nonneg`, `mul_le_mul`,
`Real.sqrt_le_sqrt`). No `2 ≤ d` is needed: `avgL = c · Σ` with `c = (d!·d)⁻¹ ≥ 0` for every `d`.

Reuse: `CritFPTAS.om_remSum_nonneg`, `CritFPTAS.om_avgL_mono` (ScaleDefs),
`CritFPTAS.DeletionTree.am_avgL_nonneg` (AngularMax), Mathlib `Real.sum_sqrt_mul_sqrt_le`,
`Real.sqrt_mul`, `Real.sqrt_mul_self`, `Real.sqrt_le_sqrt`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCClkRows

open Finset SimpleGraph

namespace NP

/-- Two-term Cauchy–Schwarz: `√(pq) + √(rs) ≤ √((p+r)(q+s))` for nonnegative reals. -/
theorem unifRem_sqrt_two {p q r s : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Real.sqrt (p * q) + Real.sqrt (r * s) ≤ Real.sqrt ((p + r) * (q + s)) := by
  have h := Real.sum_sqrt_mul_sqrt_le (Finset.univ : Finset (Fin 2)) (f := ![p, r]) (g := ![q, s])
    (by intro i; fin_cases i <;> simp [hp, hr]) (by intro i; fin_cases i <;> simp [hq, hs])
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [Real.sqrt_mul hp, Real.sqrt_mul hr, Real.sqrt_mul (add_nonneg hp hr)]
  simpa using h

/-- Cauchy–Schwarz over the letters: `avgL √(xy) ≤ √(avgL x · avgL y)` for nonnegative `x, y`. -/
theorem unifRem_sqrt_avgL {d : ℕ} (x y : Letter d → ℝ) (hx : ∀ ℓ, 0 ≤ x ℓ) (hy : ∀ ℓ, 0 ≤ y ℓ) :
    DeletionTree.avgL (fun ℓ => Real.sqrt (x ℓ * y ℓ)) ≤
      Real.sqrt (DeletionTree.avgL x * DeletionTree.avgL y) := by
  unfold DeletionTree.avgL
  have hc0 : (0 : ℝ) ≤ (((d.factorial * d : ℕ) : ℝ))⁻¹ := by positivity
  have hcs := Real.sum_sqrt_mul_sqrt_le (Finset.univ : Finset (Letter d)) hx hy
  have e : ∀ ℓ, Real.sqrt (x ℓ * y ℓ) = Real.sqrt (x ℓ) * Real.sqrt (y ℓ) :=
    fun ℓ => Real.sqrt_mul (hx ℓ) _
  have hX : 0 ≤ ∑ ℓ, x ℓ := Finset.sum_nonneg fun ℓ _ => hx ℓ
  simp_rw [e]
  set c : ℝ := (((d.factorial * d : ℕ) : ℝ))⁻¹
  have hre : c * (∑ ℓ, x ℓ) * (c * ∑ ℓ, y ℓ) = (c * c) * ((∑ ℓ, x ℓ) * ∑ ℓ, y ℓ) := by ring
  rw [hre, Real.sqrt_mul (mul_self_nonneg c), Real.sqrt_mul_self hc0, Real.sqrt_mul hX]
  exact mul_le_mul_of_nonneg_left hcs hc0

/-- The pointwise claim: `remSum(√(aa')) ≤ √(remSum a · remSum a')` from every prefix and horizon. -/
theorem unifRem_sqrt_remSum {d : ℕ} (live : LiveP d) (a a' : Fn d) (ha : ∀ t w, 0 ≤ a t w)
    (ha' : ∀ t w, 0 ≤ a' t w) : ∀ (k t : ℕ) (w : Word d t),
      remSum live (fun t w => Real.sqrt (a t w * a' t w)) k t w ≤
        Real.sqrt (remSum live a k t w * remSum live a' k t w)
  | 0, t, w => by simp [remSum]
  | k + 1, t, w => by
    simp only [remSum]
    split_ifs with hw
    · have h1 := om_avgL_mono (fun ℓ => unifRem_sqrt_remSum live a a' ha ha' k (t + 1) (ext w ℓ))
      have h2 := unifRem_sqrt_avgL (fun ℓ => remSum live a k (t + 1) (ext w ℓ))
        (fun ℓ => remSum live a' k (t + 1) (ext w ℓ))
        (fun ℓ => om_remSum_nonneg live a ha k _ _) (fun ℓ => om_remSum_nonneg live a' ha' k _ _)
      have h3 := unifRem_sqrt_two (ha t w) (ha' t w)
        (DeletionTree.am_avgL_nonneg (fun ℓ => om_remSum_nonneg live a ha k (t + 1) (ext w ℓ)))
        (DeletionTree.am_avgL_nonneg (fun ℓ => om_remSum_nonneg live a' ha' k (t + 1) (ext w ℓ)))
      linarith
    · simp

/-- **[SQRT-NORM]** proved; signature verbatim the frozen `SCClkRowsNodes.lean:88` `N.unifRem_sqrt`
(exterior.tex §`forecast`: "Both norms satisfy `‖√(YY')‖ ≤ √(‖Y‖‖Y'‖)` for nonnegative arguments
by Cauchy–Schwarz"). -/
theorem unifRem_sqrt {d : ℕ} (live : LiveP d) (a a' : Fn d) (ha : ∀ t w, 0 ≤ a t w)
    (ha' : ∀ t w, 0 ≤ a' t w) {K K' : ℝ} (hK : UnifRem live a K) (hK' : UnifRem live a' K') :
    UnifRem live (fun t w => Real.sqrt (a t w * a' t w)) (Real.sqrt (K * K')) := by
  intro k t w
  refine (unifRem_sqrt_remSum live a a' ha ha' k t w).trans (Real.sqrt_le_sqrt ?_)
  have h0 := om_remSum_nonneg live a ha k t w
  have h0' := om_remSum_nonneg live a' ha' k t w
  exact mul_le_mul (hK k t w) (hK' k t w) h0' (h0.trans (hK k t w))

/-- `NP.unifRem_sqrt` under the name requested by the prover task (same type, verbatim). -/
theorem unifRem_sqrt_proof {d : ℕ} (live : LiveP d) (a a' : Fn d) (ha : ∀ t w, 0 ≤ a t w)
    (ha' : ∀ t w, 0 ≤ a' t w) {K K' : ℝ} (hK : UnifRem live a K) (hK' : UnifRem live a' K') :
    UnifRem live (fun t w => Real.sqrt (a t w * a' t w)) (Real.sqrt (K * K')) :=
  unifRem_sqrt live a a' ha ha' hK hK'

end NP

end SCClkRows
end CritFPTAS
