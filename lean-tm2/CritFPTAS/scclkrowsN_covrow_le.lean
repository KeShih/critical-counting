import CritFPTAS.SCClkRowsDefsStmt

/-!
# scclkrows node `covrow_le` ([ROW], glue; v1, review P2): proof (sorry-free)

Frozen statement: `SCClkRowsNodes.lean` v1, line 589 (`CritFPTAS.SCClkRows.N.covrow_le`),
signature copied verbatim from `frozen/scclkrows/plan/PlanSigs.lean:273` (node-file convention,
design report §11.2), with the four `may_assume` hypotheses
`(H_row_disc : RowDiscStmt d) (H_tlim_pot : TlimPotStmt d) (H_tlim_approx : TlimApproxStmt d)
(H_row_cont : RowContStmt d)` appended after the frozen binders. `covrow_le_proof` is the theorem
under the prover-task name, `covrow_le` the same theorem under its plan name (the name the assembly
`scclkrowsFinal.lean` calls as `NP.covrow_le`).

Source (clocks.md §5: "At a row `v` the part with the large source has squared row norm on `𝓑`
bounded by `C(TV')(v)` … For the rest … the total squared norm of the remaining entries of row `v`
on a target set `U ⊂ 𝓑∖{v}` is at most `C Σ_r r^{-8} Σ_{x∈U} G^H_{≤10r}(v,x)`"; observing.tex
§`clockrest`: "This gives a deterministic bound for each source before taking a supremum over
models … extending to zero activities by continuity of (normcov)").

## Proof (design log §10.3, the ROW glue)

From `H_row_disc` take the admissible tuple `α, δ, C_q, A, M`, the constant `C ≥ 0`, the (C11)
properties of `V'` (`V' ≥ 0`, `‖V'‖_G ≤ C_J` on graphs of maximum degree `≤ d+1`, `V'`
approximable by cycles) and the discrete row bound at positive activities. Let `C_T` be the
constant of `H_tlim_pot` at `(α, δ, C_q)` (fixed before the graph). Keep `α, δ, C_q, A, M, C` and
put `C_W = C_T · C_J`.

1. **`W ≥ 0`, `‖W‖_G ≤ C_W`.** `Wlim G d α δ C_q A M = Tlim G d α δ C_q (V'fun G d A M)` by `rfl`
   (`N.wlim_eq_tlim`), so `H_tlim_pot` at `f = V'`, `K = C_J` gives both.
2. **`W` approximable by cycles.** `H_tlim_approx` at `f = fun V G _ => V'fun G d A M` (nonnegative
   under the degree bound, approximable by `H_row_disc`); the result is `W` by `rfl`.
3. **The row bound.** Fix the data `P, t, u, T, b, v, U` and put
   `R = C W(v) + C Σ_k 4^{-4k} Σ_{x∈U} G^H_{≤10·2^k}(v,x)` (independent of the activities).
   `H_row_cont` (at the graph `P.GS`, `b ∈ [0, λ_c]` from `IsModel`) reduces the bound to
   activities `b'` in `[0, λ_c]` that are positive on `T`. Such a `b'` is again a model
   (`T ⊆ extV` is unchanged), so `H_row_disc` gives `C_n` with, for all `j`,
   `S(b') ≤ C a_j + C Σ + C_n/(j+1)`, `a_j = (𝖳_{j+1}V')(v)`. By `H_tlim_pot` (`P.GS` has maximum
   degree `≤ d+1`, `DirectedProblem.GS_degree_le`) `a_j ≤ C_T C_J` for all `j`, so
   `a_j < liminf a + η` frequently (`Filter.frequently_lt_of_liminf_lt`, cobounded by the upper
   bound) and `C_n/(j+1) < η` eventually (`tendsto_one_div_add_atTop_nhds_zero_nat`); at a common
   `j`, `S(b') ≤ C·W(v) + CΣ + (C+1)η`, and `η → 0` (`le_of_forall_pos_le_add`, the lemma
   `covrow_le_liminf_glue`).

## Reuse (REUSE FIRST)

The `may_assume` types `RowDiscStmt`, `TlimPotStmt`, `TlimApproxStmt`, `RowContStmt`
(`SCClkRowsDefsStmt`); the definitions `Wlim`, `Tlim`, `TV'`, `Tj`, `V'fun`, `IsModel`, `PotLe`,
`ApproxCyc` (`SCClkRowsDefs`/`SCClkRowsDefsStmt`); `DirectedProblem.GS_degree_le` (ScaleLocal,
root). Mathlib: `Filter.frequently_lt_of_liminf_lt`, `Filter.isCoboundedUnder_ge_of_le`,
`Filter.Frequently.and_eventually`, `Filter.Frequently.exists`,
`tendsto_one_div_add_atTop_nhds_zero_nat`, `Filter.Tendsto.const_mul`, `Filter.Tendsto.eventually`,
`gt_mem_nhds`, `le_of_forall_pos_le_add`. No new infrastructure.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace CritFPTAS
namespace SCClkRows
namespace NP

open Finset SimpleGraph Filter Topology

/-- **The `liminf` in `j`** (pure real analysis): if `S ≤ C a_j + B + C_n/(j+1)` for every `j`, with
`C ≥ 0` and `a` bounded above, then `S ≤ C · liminf_j a_j + B`. -/
theorem covrow_le_liminf_glue {a : ℕ → ℝ} {S C B Cn K : ℝ} (hC : 0 ≤ C) (hK : ∀ j, a j ≤ K)
    (h : ∀ j : ℕ, S ≤ C * a j + B + Cn / ((j : ℝ) + 1)) :
    S ≤ C * Filter.liminf a Filter.atTop + B := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set L := Filter.liminf a Filter.atTop with hL
  set η := ε / (C + 1) with hη
  have hC1 : 0 < C + 1 := by linarith
  have hη0 : 0 < η := div_pos hε hC1
  have hfreq : ∃ᶠ j in Filter.atTop, a j < L + η :=
    Filter.frequently_lt_of_liminf_lt (Filter.isCoboundedUnder_ge_of_le Filter.atTop hK)
      (by linarith)
  have htend : Tendsto (fun j : ℕ => Cn * (1 / ((j : ℝ) + 1))) atTop (𝓝 (Cn * 0)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.const_mul Cn
  rw [mul_zero] at htend
  have hev : ∀ᶠ j : ℕ in Filter.atTop, Cn * (1 / ((j : ℝ) + 1)) < η :=
    htend.eventually (gt_mem_nhds hη0)
  obtain ⟨j, hj1, hj2⟩ := (hfreq.and_eventually hev).exists
  have hj2' : Cn / ((j : ℝ) + 1) < η := by rwa [mul_one_div] at hj2
  have hCη : (C + 1) * η = ε := by
    rw [hη, mul_div_cancel₀ _ hC1.ne']
  have hCa : C * a j ≤ C * (L + η) := mul_le_mul_of_nonneg_left hj1.le hC
  calc S ≤ C * a j + B + Cn / ((j : ℝ) + 1) := h j
    _ ≤ C * (L + η) + B + η := by linarith
    _ = C * L + B + (C + 1) * η := by ring
    _ = C * L + B + ε := by rw [hCη]

/-- **[ROW]** under the prover-task name; signature verbatim from the frozen template
(`frozen/scclkrows/plan/PlanSigs.lean:273`), with the `may_assume` hypotheses `H_row_disc`,
`H_tlim_pot`, `H_tlim_approx`, `H_row_cont`. -/
theorem covrow_le_proof {d : ℕ} (hd : 2 ≤ d) (hop : OpCovStmt)
    (H_row_disc : RowDiscStmt d)
    (H_tlim_pot : TlimPotStmt d)
    (H_tlim_approx : TlimApproxStmt d)
    (H_row_cont : RowContStmt d) : RowStmt d := by
  obtain ⟨α, δ, Cq, A, M, C, hα0, hα1, hδ0, hδ1, hCq, hA, hM, hC, ⟨CJ, hV'⟩, hV'cyc, hdisc⟩ :=
    H_row_disc
  obtain ⟨CT, hCT, hT⟩ := H_tlim_pot hα0 hα1 hδ0 hδ1 hCq
  refine ⟨α, δ, Cq, A, M, C, CT * CJ, hα0, hα1, hδ0, hδ1, hCq, hA, hM, hC, ?_, ?_, ?_⟩
  · -- 1. `W ≥ 0` and `‖W‖_G ≤ C_T C_J` (`Wlim = Tlim V'` by `rfl`)
    intro V _ _ G _ hdeg
    obtain ⟨h0, hpot⟩ := hV' V G hdeg
    obtain ⟨-, hW0, hWpot⟩ := hT V G hdeg (V'fun G d A M) h0 CJ hpot
    exact ⟨hW0, hWpot⟩
  · -- 2. `W` is approximable by cycles (`Tlim` of the approximable `V'`)
    exact H_tlim_approx hα0 hα1 hδ0 hδ1 hCq (fun V _ _ G _ _ => V'fun G d A M)
      (fun V _ _ G _ hdeg x => (hV' V G hdeg).1 x) hV'cyc
  · -- 3. the row bound: positive activities, the `liminf` in `j`, then `row_cont`
    intro V _ _ P t u hlive T b hmod v hv U hU
    refine H_row_cont P.GS T U v
      (C * Wlim P.GS d α δ Cq A M v +
        C * ∑ k ∈ range (Fintype.card V + 1), (((2 : ℝ) ^ k)⁻¹) ^ 8 *
          ∑ x ∈ U, SCGreen.greenLe (SCForest.exH P (SCGreen.barePath P u)) d (10 * 2 ^ k) v x)
      hmod.2 (fun b' hb' hpos => ?_)
    obtain ⟨Cn, hCn⟩ := hdisc V P t u hlive T b' ⟨hmod.1, hb'⟩ hpos v hv U hU
    obtain ⟨h0, hpot⟩ := hV' V P.GS P.GS_degree_le
    obtain ⟨hbd, -, -⟩ := hT V P.GS P.GS_degree_le (V'fun P.GS d A M) h0 CJ hpot
    exact covrow_le_liminf_glue (a := fun j => TV' P.GS d α δ Cq A M (j + 1) v) hC
      (fun j => (hbd j v).2) hCn

/-- **[ROW]** under its plan name (§11.2; called by the assembly as `NP.covrow_le`); signature
verbatim from the frozen template. -/
theorem covrow_le {d : ℕ} (hd : 2 ≤ d) (hop : OpCovStmt)
    (H_row_disc : RowDiscStmt d)
    (H_tlim_pot : TlimPotStmt d)
    (H_tlim_approx : TlimApproxStmt d)
    (H_row_cont : RowContStmt d) : RowStmt d :=
  covrow_le_proof hd hop H_row_disc H_tlim_pot H_tlim_approx H_row_cont

end NP
end SCClkRows
end CritFPTAS
