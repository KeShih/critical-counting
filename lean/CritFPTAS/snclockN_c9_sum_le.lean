import CritFPTAS.SCClockAPI

/-!
# snclock node `C9.c9_sum_le` (C9-REAL, review item 4)

Node file of the snclock v1 parallel plan (`reports/SCCLOCK-design.md` §10; node-file convention
§10.2): namespace `CritFPTAS.SCClock.N`, main theorem `c9_sum_le` with the binders and conclusion of
the frozen statement `CritFPTAS.SCClock.C9.c9_sum_le` (`SCClockNodes.lean:385`) copied verbatim,
plus the single `may_assume` hypothesis `H_c9_qerr_sum_le` (the frozen statement
`C9.c9_qerr_sum_le` with `V`, `M` fixed, all other binders quantified), appended before the colon
exactly as in `scratch/snclock/PlanSigs.lean`. `c9_sum_le_proof` is the same theorem under the name
requested by the prover task.

Statement ((C9), discrete, with its remainder bounded):
`|E[B_KY_KB_Kᵀ](x,y) − Y_0(x,y) − ∑_{k<K} E[ε B_k(R^sR^{sᵀ} − R^lR^{lᵀ})B_kᵀ](x,y)|
  ≤ K D ε² + 16|V|²β²|S||B∩S| ε / a_min²`.

Source: `clocks.md` §4, "taking expectations of the product differential of `B_tY_tB_tᵀ` gives
`Y_0 = E[B_δY_δB_δᵀ] + ∫_0^δ E[(B_tR^l_t)(B_tR^l_t)ᵀ − (B_tR^s_t)(B_tR^s_t)ᵀ] dt` (C9)";
`G1-clocks.md` §6 items 5–6.

Proof.
1. `C9.c9_sum` (exact): `E[B_KY_KB_Kᵀ](x,y) = Y_0(x,y) + ∑_{k<K} ∑_{r ∈ recs k} P(r) ·
   (ε B_r(R^sR^{sᵀ} − R^lR^{lᵀ})B_rᵀ + B_r(X_r − (1+εA_r)E_r(1+εA_r)ᵀ)B_rᵀ)(x,y)`, with
   `X_r = ε²(A Y A ᵀ − A RRᵀ − RRᵀAᵀ) − ε³ A RRᵀ Aᵀ` (at `Y_k`) and `E_r = Q_k − εRRᵀ`.
   So the quantity inside `|·|` is `∑_k ∑_r P(r) · (B_r(X_r − (1+εA_r)E_r(1+εA_r)ᵀ)B_rᵀ)(x,y)`.
2. Sandwich identity (`c9_sum_le_sandwich`):
   `B(X − (1+εA)E(1+εA)ᵀ)Bᵀ = BXBᵀ − (B(1+εA))E(B(1+εA))ᵀ`.
3. Triangle inequality (`abs_sum_le_sum_abs`, `abs_sub`), `P(r) ≥ 0` (`recordProb_nonneg`):
   each term is `≤ P(r)·|(B_rX_rB_rᵀ)(x,y)| + P(r)·|(L_rE_rL_rᵀ)(x,y)|`, `L_r = B_r(1+εA_r)`.
4. `hD r`, with `r.length = k` for `r ∈ recs k` (`length_of_mem_recs`), bounds the first part by
   `P(r)·Dε²`; `sum_recordProb` sums it to `K D ε²`.
5. The second part, summed, is exactly the left side of `H_c9_qerr_sum_le` at
   `Lf := fun r => B_r(1+εA_r)` (`hL` is its entry bound).

Reuse: `CritFPTAS.SCClock.C9.c9_sum` (`SCClockAPI.lean`); `CritFPTAS.SCClock.ClockData.sum_recordProb`,
`length_of_mem_recs` (`SCClock.lean`); `CritFPTAS.SCClock.ClockData.recordProb_nonneg`
(`SCClockEst.lean`); Mathlib `Matrix.mul_sub`, `Matrix.sub_mul`, `Matrix.transpose_mul`,
`Matrix.mul_assoc`, `Matrix.add_apply`, `Matrix.sub_apply`, `Finset.abs_sum_le_sum_abs`,
`Finset.sum_sub_distrib`, `Finset.sum_add_distrib`, `Finset.sum_mul`, `Finset.sum_const`,
`Finset.card_range`, `abs_sub`, `abs_mul`, `abs_of_nonneg`, `add_sub_cancel_left`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCClock.N

open Finset CritFPTAS.SCClock CritFPTAS.SCClock.ClockData

section C9S

open Matrix C9

variable {V : Type*} [Fintype V] [DecidableEq V] {M : ClockData V}

/-- Helper (sandwich identity): `B(X − (1+εA)E(1+εA)ᵀ)Bᵀ = BXBᵀ − (B(1+εA))E(B(1+εA))ᵀ`. -/
theorem c9_sum_le_sandwich (B A X E : Matrix V V ℝ) (ε : ℝ) :
    B * (X - (1 + ε • A) * E * (1 + ε • A)ᵀ) * Bᵀ =
      B * X * Bᵀ - (B * (1 + ε • A)) * E * (B * (1 + ε • A))ᵀ := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-- Helper (one record): `|P·(u + (v − w)) − P·u| ≤ P·b + P·|w|` from `P ≥ 0`, `|v| ≤ b`. -/
theorem c9_sum_le_term {P u v w b : ℝ} (hP : 0 ≤ P) (hv : |v| ≤ b) :
    |P * (u + (v - w)) - P * u| ≤ P * b + P * |w| := by
  have h : P * (u + (v - w)) - P * u = P * (v - w) := by ring
  rw [h, abs_mul, abs_of_nonneg hP, ← mul_add]
  exact mul_le_mul_of_nonneg_left ((abs_sub v w).trans (by linarith)) hP

/-- **(C9), discrete, with its remainder bounded** (node form: the frozen statement of
`C9.c9_sum_le`, `SCClockNodes.lean:385`, verbatim, plus the `may_assume` hypothesis
`H_c9_qerr_sum_le`, the frozen statement of `C9.c9_qerr_sum_le` with `V`, `M` fixed).

Source: `clocks.md` §4, "taking expectations of the product differential of `B_tY_tB_tᵀ` gives
`Y_0 = E[B_δY_δB_δᵀ] + ∫_0^δ E[(B_tR^l_t)(B_tR^l_t)ᵀ − (B_tR^s_t)(B_tR^s_t)ᵀ] dt` (C9)";
`G1-clocks.md` §6 items 5–6. -/
theorem c9_sum_le (hM : M.Valid) (hεn : 2 * (M.S.card : ℝ) * M.ε ≤ 1)
    (Bf Af Rf Rsf Rlf : List (Finset V) → Matrix V V ℝ) (hB0 : Bf [] = 1)
    (hBs : ∀ N r, Bf (N :: r) = Bf r * (1 + M.ε • Af r))
    (hRR : ∀ r, Rf r * (Rf r)ᵀ = Pmat M (annSet r) r.length) (hR : ∀ r, Rf r = Rsf r + Rlf r)
    (hAY : ∀ r, Af r * Ymat M (annSet r) r.length = Rsf r * (Rf r)ᵀ)
    {β amin D : ℝ} (hamin : 0 < amin) (ha : ∀ v, amin ≤ M.a v)
    (hL : ∀ r u v, |(Bf r * (1 + M.ε • Af r)) u v| ≤ β) (x y : V)
    (hD : ∀ r, |(Bf r * (M.ε ^ 2 • (Af r * Ymat M (annSet r) r.length * (Af r)ᵀ -
        Af r * (Rf r * (Rf r)ᵀ) - Rf r * (Rf r)ᵀ * (Af r)ᵀ) -
        M.ε ^ 3 • (Af r * (Rf r * (Rf r)ᵀ) * (Af r)ᵀ)) * (Bf r)ᵀ) x y| ≤ D * M.ε ^ 2)
    (K : ℕ)
    (H_c9_qerr_sum_le : M.Valid → 2 * (M.S.card : ℝ) * M.ε ≤ 1 →
      ∀ (Lf Rf : List (Finset V) → Matrix V V ℝ) {β amin : ℝ}, 0 < amin →
      (∀ v, amin ≤ M.a v) → (∀ r u v, |Lf r u v| ≤ β) →
      (∀ r, Rf r * (Rf r)ᵀ = Pmat M (annSet r) r.length) → ∀ (K : ℕ) (x y : V),
      ∑ k ∈ range K, ∑ r ∈ M.recs k, M.recordProb r *
          |(Lf r * (Qmat M (annSet r) k - M.ε • (Rf r * (Rf r)ᵀ)) * (Lf r)ᵀ) x y| ≤
        16 * (Fintype.card V : ℝ) ^ 2 * β ^ 2 * (M.S.card : ℝ) * ((M.B ∩ M.S).card : ℝ) * M.ε /
          amin ^ 2) :
    |∑ r ∈ M.recs K, M.recordProb r * (Bf r * Ymat M (annSet r) K * (Bf r)ᵀ) x y -
        Ymat M ∅ 0 x y -
        ∑ k ∈ range K, ∑ r ∈ M.recs k, M.recordProb r *
          (M.ε • (Bf r * (Rsf r * (Rsf r)ᵀ - Rlf r * (Rlf r)ᵀ) * (Bf r)ᵀ)) x y| ≤
      (K : ℝ) * D * M.ε ^ 2 +
        16 * (Fintype.card V : ℝ) ^ 2 * β ^ 2 * (M.S.card : ℝ) * ((M.B ∩ M.S).card : ℝ) *
          M.ε / amin ^ 2 := by
  have hq := H_c9_qerr_sum_le hM hεn (fun r => Bf r * (1 + M.ε • Af r)) Rf hamin ha hL hRR K x y
  rw [C9.c9_sum hM Bf Af Rf Rsf Rlf hB0 hBs hR hAY K x y, add_sub_cancel_left,
    ← sum_sub_distrib]
  calc _ ≤ ∑ k ∈ range K, ∑ r ∈ M.recs k, (M.recordProb r * (D * M.ε ^ 2) +
          M.recordProb r * |((Bf r * (1 + M.ε • Af r)) *
            (Qmat M (annSet r) k - M.ε • (Rf r * (Rf r)ᵀ)) * (Bf r * (1 + M.ε • Af r))ᵀ : Matrix V V ℝ) x y|) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
        rw [← sum_sub_distrib]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r hr => ?_)
        have hlen := length_of_mem_recs hr
        have hD' := hD r
        rw [hlen] at hD'
        rw [Matrix.add_apply, c9_sum_le_sandwich, Matrix.sub_apply]
        exact c9_sum_le_term (recordProb_nonneg hM r) hD'
    _ = (K : ℝ) * D * M.ε ^ 2 + ∑ k ∈ range K, ∑ r ∈ M.recs k, M.recordProb r *
          |((Bf r * (1 + M.ε • Af r)) *
            (Qmat M (annSet r) k - M.ε • (Rf r * (Rf r)ᵀ)) * (Bf r * (1 + M.ε • Af r))ᵀ : Matrix V V ℝ) x y| := by
        simp only [sum_add_distrib]
        congr 1
        have h1 : ∀ k ∈ range K,
            ∑ r ∈ M.recs k, M.recordProb r * (D * M.ε ^ 2) = D * M.ε ^ 2 := by
          intro k _
          rw [← sum_mul, sum_recordProb hM k, one_mul]
        rw [sum_congr rfl h1, sum_const, card_range, nsmul_eq_mul]
        ring
    _ ≤ _ := add_le_add le_rfl hq

/-- **`c9_sum_le_proof`**: the node theorem `c9_sum_le` under the name requested by the prover task
(frozen statement of `C9.c9_sum_le` verbatim, plus the `may_assume` hypothesis `H_c9_qerr_sum_le`). -/
theorem c9_sum_le_proof (hM : M.Valid) (hεn : 2 * (M.S.card : ℝ) * M.ε ≤ 1)
    (Bf Af Rf Rsf Rlf : List (Finset V) → Matrix V V ℝ) (hB0 : Bf [] = 1)
    (hBs : ∀ N r, Bf (N :: r) = Bf r * (1 + M.ε • Af r))
    (hRR : ∀ r, Rf r * (Rf r)ᵀ = Pmat M (annSet r) r.length) (hR : ∀ r, Rf r = Rsf r + Rlf r)
    (hAY : ∀ r, Af r * Ymat M (annSet r) r.length = Rsf r * (Rf r)ᵀ)
    {β amin D : ℝ} (hamin : 0 < amin) (ha : ∀ v, amin ≤ M.a v)
    (hL : ∀ r u v, |(Bf r * (1 + M.ε • Af r)) u v| ≤ β) (x y : V)
    (hD : ∀ r, |(Bf r * (M.ε ^ 2 • (Af r * Ymat M (annSet r) r.length * (Af r)ᵀ -
        Af r * (Rf r * (Rf r)ᵀ) - Rf r * (Rf r)ᵀ * (Af r)ᵀ) -
        M.ε ^ 3 • (Af r * (Rf r * (Rf r)ᵀ) * (Af r)ᵀ)) * (Bf r)ᵀ) x y| ≤ D * M.ε ^ 2)
    (K : ℕ)
    (H_c9_qerr_sum_le : M.Valid → 2 * (M.S.card : ℝ) * M.ε ≤ 1 →
      ∀ (Lf Rf : List (Finset V) → Matrix V V ℝ) {β amin : ℝ}, 0 < amin →
      (∀ v, amin ≤ M.a v) → (∀ r u v, |Lf r u v| ≤ β) →
      (∀ r, Rf r * (Rf r)ᵀ = Pmat M (annSet r) r.length) → ∀ (K : ℕ) (x y : V),
      ∑ k ∈ range K, ∑ r ∈ M.recs k, M.recordProb r *
          |(Lf r * (Qmat M (annSet r) k - M.ε • (Rf r * (Rf r)ᵀ)) * (Lf r)ᵀ) x y| ≤
        16 * (Fintype.card V : ℝ) ^ 2 * β ^ 2 * (M.S.card : ℝ) * ((M.B ∩ M.S).card : ℝ) * M.ε /
          amin ^ 2) :
    |∑ r ∈ M.recs K, M.recordProb r * (Bf r * Ymat M (annSet r) K * (Bf r)ᵀ) x y -
        Ymat M ∅ 0 x y -
        ∑ k ∈ range K, ∑ r ∈ M.recs k, M.recordProb r *
          (M.ε • (Bf r * (Rsf r * (Rsf r)ᵀ - Rlf r * (Rlf r)ᵀ) * (Bf r)ᵀ)) x y| ≤
      (K : ℝ) * D * M.ε ^ 2 +
        16 * (Fintype.card V : ℝ) ^ 2 * β ^ 2 * (M.S.card : ℝ) * ((M.B ∩ M.S).card : ℝ) *
          M.ε / amin ^ 2 :=
  c9_sum_le hM hεn Bf Af Rf Rsf Rlf hB0 hBs hRR hR hAY hamin ha hL x y hD K H_c9_qerr_sum_le

end C9S

end CritFPTAS.SCClock.N

#print axioms CritFPTAS.SCClock.N.c9_sum_le
#print axioms CritFPTAS.SCClock.N.c9_sum_le_proof
