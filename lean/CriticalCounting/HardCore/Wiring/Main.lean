import CriticalCounting.HardCore.Wiring.Estimator

/-!
# End-to-end correctness of the hard-core algorithm from the forecast theorem (deliverable (d))

Paper, §2: "Choose `L = C_d⌈1 + log((n + 2)/ε)⌉` sufficiently large. ... Delete vertices
successively, multiplying `1 + λ ∏_i sech² Y_i` at each deletion, with the vertex and earlier
neighbors vacant for the directed calls. Each log factor has coordinate derivatives bounded by
two." (Theorem 1, hard-core part: the output `Ẑ` satisfies `|log Ẑ − log Z(G)| ≤ ε`.)

## The algorithm `hcAlgorithm`

For a simple graph `G` of maximum degree `≤ d + 1` (`d = Δ − 1 ≥ 2`): fix the injective port
numbering `portsOf G` (neighbours enumerated in a fixed order), delete the vertices in the order
`l`, and multiply the factors `1 + λ_c ∏ sech² Ŷ_i` (`hcEstimate`), where every angle `Ŷ_i` is the
output of `estimatorA supp C n ε` (`Estimator.lean`) called on the induced residual graph `G[S]`
at the directed root through port `i` (`Residual.estimate`), `n = |V|`.

## Main results

* `hardcore_correct_of_forecastAt`: under `ForecastAt d C` (the forecast estimate with exponent
  `C` at the fixed neighbourhood) and `GramPieces supp` (Gram-matching pieces),
  `|log Ẑ − log Z(G)| ≤ ε` for every `ε > 0`.
* `hardcore_correct_of_forecast`: **the paper's statement, conditional on `ForecastTheorem`**:
  there is `C` such that for every piece supplier satisfying `GramPieces`, every graph of maximum
  degree `≤ d + 1`, every vertex order and every `ε > 0`, `|log Ẑ − log Z(G)| ≤ ε`.
* `hardcore_correct_exact_pieces`: with the exact-information supplier the Gram hypothesis holds
  (`gramPieces_exact`), so the hypotheses of the theorem are jointly consistent given
  `ForecastTheorem` (this instance has exponential size and says nothing about time).
* `portsOf`, `portsOf_inj`: an injective port numbering for every simple graph of maximum degree
  `≤ d + 1`.
* `Lc_le_paper`: the precision is `L ≤ K_d (1 + log((n + 2)/ε))` for `0 < ε ≤ 1` (the paper's
  order); the order is `h = ⌈L^C⌉`; the coefficient bound is polynomial (`Budget.lean`,
  `coefB_le`).

## Remaining hypotheses

`ForecastTheorem` (Appendices D–E, stated in `Seeds/Forecast.lean`, not proved) and
`GramPieces supp` (§2 "Finite measures"; the exact form the constructing lane must deliver).
The parameters are explicit (`Lc`, `hc`, `Lf`, `hf`, `tauP`, `eP`, `εpP` in `Estimator.lean`):
`L = max(2 + log(2n + 3), 4 log(8(κ_d + 1)(d + 1)(n + 1)²/ε)) = O_d(1 + log((n + 2)/ε))`,
`h = ⌈L^C⌉`.

## Deviations

* No running time is claimed (no cost model). The coefficient bound `coefB` is polynomial
  (`coefB_le`), the Gram tolerance `εG` is explicit.
* `GramPieces` is a correctness property of the supplied pieces; it is satisfied by the exact
  law (`gramPieces_exact`), so for correctness alone the theorem depends only on
  `ForecastTheorem` (`hardcore_correct_exact_pieces`); the paper's content in §2 "Finite
  measures" is the efficient deterministic construction of the pieces.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting.Wiring

open Finset CriticalCounting.Product

/-! ### An injective port numbering -/

section Ports

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {d : ℕ}

/-- Ports: the neighbours of `v` in the fixed enumeration of `neighborFinset v`; the remaining
ports are missing. -/
def portsOf (hdeg : ∀ v, G.degree v ≤ d + 1) : PortNumbering G d where
  nbr v i := if h : (i : ℕ) < (G.neighborFinset v).card then
      some ((G.neighborFinset v).equivFin.symm ⟨i, h⟩).1 else none
  adj_iff v u := by
    constructor
    · intro hadj
      have hu : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr hadj
      set j := (G.neighborFinset v).equivFin ⟨u, hu⟩ with hj
      have hjd : (j : ℕ) < d + 1 :=
        lt_of_lt_of_le j.isLt (by rw [G.card_neighborFinset_eq_degree]; exact hdeg v)
      refine ⟨⟨j, hjd⟩, ?_⟩
      rw [dif_pos j.isLt]
      simp only [hj, Fin.eta, Equiv.symm_apply_apply]
    · rintro ⟨i, hi⟩
      split_ifs at hi with h
      · cases hi
        exact (G.mem_neighborFinset v _).mp ((G.neighborFinset v).equivFin.symm ⟨i, h⟩).2

/-- The port numbering is injective. -/
theorem portsOf_inj (hdeg : ∀ v, G.degree v ≤ d + 1) : (portsOf G hdeg).PortInj := by
  intro v i j u hi hj
  change (if h : (i : ℕ) < (G.neighborFinset v).card then
      some ((G.neighborFinset v).equivFin.symm ⟨i, h⟩).1 else none) = some u at hi
  change (if h : (j : ℕ) < (G.neighborFinset v).card then
      some ((G.neighborFinset v).equivFin.symm ⟨j, h⟩).1 else none) = some u at hj
  split_ifs at hi hj with h1 h2
  have e : (G.neighborFinset v).equivFin.symm ⟨i, h1⟩
      = (G.neighborFinset v).equivFin.symm ⟨j, h2⟩ := by
    apply Subtype.ext
    rw [Option.some.injEq] at hi hj
    rw [hi, hj]
  have e2 := (G.neighborFinset v).equivFin.symm.injective e
  exact Fin.ext (by simpa using congrArg Fin.val e2)

end Ports

/-! ### The precision has the paper's order -/

/-- `L = O_d(1 + log((n + 2)/ε))` (the paper's `L = C_d⌈1 + log((n + 2)/ε)⌉`), with an explicit
constant depending on `d` only. -/
theorem Lc_le_paper (d n : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Lc d n ε ≤ (4 * Real.log (8 * (kappaConst d + 1) * ((d : ℝ) + 1)) + 12)
      * (1 + Real.log (((n : ℝ) + 2) / ε)) := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hd0 : (0 : ℝ) ≤ d := d.cast_nonneg
  have hk := kappaConst_nonneg d
  have hcpos : 0 < 8 * (kappaConst d + 1) * ((d : ℝ) + 1) := by positivity
  have hc0 : 0 ≤ Real.log (8 * (kappaConst d + 1) * ((d : ℝ) + 1)) :=
    Real.log_nonneg (by nlinarith)
  have hq : 1 ≤ ((n : ℝ) + 2) / ε := by rw [le_div_iff₀ hε]; linarith
  have hΛ0 : 0 ≤ Real.log (((n : ℝ) + 2) / ε) := Real.log_nonneg hq
  have hX : Xc d n ε = 8 * (kappaConst d + 1) * ((d : ℝ) + 1) * (((n : ℝ) + 1) ^ 2 / ε) := by
    unfold Xc etaT; field_simp; ring
  have hq3 : ((n : ℝ) + 1) ^ 2 / ε ≤ (((n : ℝ) + 2) / ε) ^ 3 := by
    rw [div_pow, div_le_div_iff₀ hε (pow_pos hε 3)]
    have hε3 : ε ^ 3 ≤ ε := by nlinarith [sq_nonneg ε, mul_pos hε hε]
    have hp : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 2) ^ 3 := by nlinarith
    have h1 : ((n : ℝ) + 1) ^ 2 * ε ^ 3 ≤ ((n : ℝ) + 2) ^ 3 * ε ^ 3 :=
      mul_le_mul_of_nonneg_right hp (by positivity)
    have h2 : ((n : ℝ) + 2) ^ 3 * ε ^ 3 ≤ ((n : ℝ) + 2) ^ 3 * ε :=
      mul_le_mul_of_nonneg_left hε3 (by positivity)
    linarith
  have hlogX : Real.log (Xc d n ε) ≤ Real.log (8 * (kappaConst d + 1) * ((d : ℝ) + 1))
      + 3 * Real.log (((n : ℝ) + 2) / ε) := by
    rw [hX, Real.log_mul hcpos.ne' (by positivity)]
    have h := Real.log_le_log (by positivity) hq3
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  have h2 : 2 + Real.log (2 * (n : ℝ) + 3) ≤ 3 + Real.log (((n : ℝ) + 2) / ε) := by
    have hle : 2 * (n : ℝ) + 3 ≤ 2 * (((n : ℝ) + 2) / ε) := by
      have : (n : ℝ) + 2 ≤ ((n : ℝ) + 2) / ε := by
        rw [le_div_iff₀ hε]; nlinarith
      linarith
    have h3 := Real.log_le_log (by positivity) hle
    rw [Real.log_mul (by norm_num) (by positivity)] at h3
    have := Real.log_two_lt_d9
    norm_num at this
    linarith
  unfold Lc
  apply max_le <;> nlinarith

/-! ### The algorithm and its correctness -/

/-- **The hard-core algorithm**: the deletion product along `l` with the estimator `estimatorA`
called on the residual graphs. -/
def hcAlgorithm {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1) (supp : PieceSupplier d) (C : ℝ) (l : List V)
    (ε : ℝ) : ℝ :=
  hcEstimate (lamC d) (Residual.estimate (portsOf G hdeg) (estimatorA supp C (Fintype.card V) ε))
    l univ

lemma budget_total (n d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    2 * (n : ℝ) * ((d : ℝ) + 1) * etaT d n ε ≤ ε := by
  unfold etaT
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hd : (0 : ℝ) ≤ d := d.cast_nonneg
  have e : 2 * (n : ℝ) * ((d : ℝ) + 1) * (ε / (2 * ((n : ℝ) + 1) * ((d : ℝ) + 1)))
      = ε * ((n : ℝ) / ((n : ℝ) + 1)) := by
    field_simp
  rw [e]
  have h1 : (n : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  nlinarith

/-- **Correctness of the hard-core algorithm** under the forecast estimate with exponent `C` and
the Gram hypothesis. -/
theorem hardcore_correct_of_forecastAt {d : ℕ} (hd : 2 ≤ d) {C : ℝ} (hFC : ForecastAt d C)
    (supp : PieceSupplier d) (hG : GramPieces supp)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) (l : List V) (hl : l.Nodup) (hcov : l.toFinset = univ)
    {ε : ℝ} (hε : 0 < ε) :
    |Real.log (hcAlgorithm G hdeg supp C l ε) - Real.log (hcZ G (lamC d) univ)| ≤ ε := by
  have h := Residual.algorithm_correct hd (portsOf G hdeg) (portsOf_inj G hdeg) l hl hcov
    (estimatorA supp C (Fintype.card V) ε) (etaT_pos hε).le
    (fun W _ _ H _ Q s hW hQ hs hS => estimatorA_accurate hd supp hG hFC hε W H Q s hW hQ hs hS)
  exact h.trans (budget_total _ _ hε)

/-- **Theorem 1 (hard-core part), conditional on the forecast theorem and the Gram hypothesis**:
there is an exponent `C` (from `ForecastTheorem`) such that for every supplier of Gram-matching
pieces, every simple graph of maximum degree `≤ d + 1`, every vertex order and every `ε > 0`,
the algorithm satisfies `|log Ẑ − log Z(G)| ≤ ε`.

Scope: `GramPieces` is satisfied by the exact-information supplier (`gramPieces_exact`), so as a
correctness statement this theorem is conditional only on `ForecastTheorem`; the algorithm takes
the piece supplier as an input, and no running-time statement is made (no cost model). -/
theorem hardcore_correct_of_forecast (hF : ForecastTheorem) {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℝ, ∀ (supp : PieceSupplier d), GramPieces supp →
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (hdeg : ∀ v, G.degree v ≤ d + 1) (l : List V), l.Nodup → l.toFinset = univ →
        ∀ ε : ℝ, 0 < ε →
          |Real.log (hcAlgorithm G hdeg supp C l ε) - Real.log (hcZ G (lamC d) univ)| ≤ ε := by
  obtain ⟨C, hC⟩ := forecastAt_of_forecastTheorem hF hd
  exact ⟨C, fun supp hG V _ _ G _ hdeg l hl hcov ε hε =>
    hardcore_correct_of_forecastAt hd hC supp hG G hdeg l hl hcov hε⟩

/-- The same with the vertex order `univ.toList`. -/
theorem hardcore_correct_univ (hF : ForecastTheorem) {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℝ, ∀ (supp : PieceSupplier d), GramPieces supp →
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (hdeg : ∀ v, G.degree v ≤ d + 1) (ε : ℝ), 0 < ε →
          |Real.log (hcAlgorithm G hdeg supp C (univ : Finset V).toList ε)
            - Real.log (hcZ G (lamC d) univ)| ≤ ε := by
  obtain ⟨C, hC⟩ := hardcore_correct_of_forecast hF hd
  exact ⟨C, fun supp hG V _ _ G _ hdeg ε hε =>
    hC supp hG V G hdeg _ (Finset.nodup_toList _) (Finset.toList_toFinset _) ε hε⟩

/-- **Consistency**: with the exact-information supplier the Gram hypothesis holds, so given
`ForecastTheorem` the hypotheses are jointly satisfiable (exponential-size instance; no claim
about time). -/
theorem hardcore_correct_exact_pieces (hF : ForecastTheorem) {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℝ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (hdeg : ∀ v, G.degree v ≤ d + 1) (l : List V), l.Nodup → l.toFinset = univ →
        ∀ ε : ℝ, 0 < ε →
          |Real.log (hcAlgorithm G hdeg (exactSupplier d) C l ε)
            - Real.log (hcZ G (lamC d) univ)| ≤ ε := by
  obtain ⟨C, hC⟩ := hardcore_correct_of_forecast hF hd
  exact ⟨C, hC (exactSupplier d) (gramPieces_exact d)⟩

end CriticalCounting.Wiring
