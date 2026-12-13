import CriticalCounting.Integration.TapesGeneral.GramReduce

/-!
# The fixed-arity Markov integral by induction on the arity

Formalizes (precision only) the paragraph "Fixed-arity Markov integral" of Appendix A of
*Critical Ising and Hard-Core Counting: compact self-contained proof*:

> Proceed by induction on the arity `r`, with arity zero trivial (unary products can also be
> evaluated by ordinary upward messages). … The Gram entry `E[g_c g_c' | y]` is a Markov
> integral of arity at most `r − 1` … Apply (Tape 1), replacing this conditional law by its
> uniform representative list. The error for the full conditional integral is
> `O(M^{-1/2} + √ζ)` by Cauchy–Schwarz; integrate over `y`. Each subsequent replacement
> concerns the current positive law, so the errors add over original nodes. Choose `M, ζ^{-1}`
> as sufficiently large fixed exponential powers of `E` and use the inductive oracle for the
> Gram. There are only `r` levels of arity recursion.

## The procedure (`arityOut`)

`arityOut Ms hMs r σ T fs` is defined by recursion on the level `r`:

* `r ≤ 1`: factors of arity `≤ 1` are split into unary functions and constants
  (`unaryFn`, `constPart`) and integrated exactly by upward messages (`unaryOut`,
  `MarkovForest.messages`);
* `r + 2`: the upward sweep `MarkovForest.output` of `Tapes/Procedure.lean` with `Ms (r + 2)`
  greedy representatives (Tape 1) per node and parent state, whose Gram oracle at node `t`,
  representatives `R`, parent state `y` and block assignments `b, b'` is the level-`r + 1`
  procedure applied to the hybrid forest `hybF T (Ms (r+2)) (t+1)` (alphabet
  `Hyb σ M = σ ⊕ (Option σ × Fin M)`) and the Gram factor list `gramFs T fs t R y b b'`
  (`GramReduce.lean`), whose arities are `≤ r + 1`.

## Main results

* `integralFactors_eq_unaryOut`: the base level is exact for arity `≤ 1`.
* `arityOut_error`: **if every factor has arity `≤ r`, then
  `|arityOut … r … T fs − E_T[∏ φ_k]| ≤ errB Ms N r |σ|`**, where `errB` is the explicit
  recursion over the `r` levels
  `errB (r+2) a = N · (1/√M + √(6 · errB (r+1) (a + (a+1) M)) · √(a + 1))`, `M = Ms (r+2)`,
  `errB 0 = errB 1 = 0`: at every level the errors add over the `N` original nodes, each
  contributing `1/√M` (Tape 1 with the variance constant) plus the Gram error of the level below.
* `errB_two`: at arity `2` the bound is `N/√M` (as for `Tapes.binaryOutput_error`).
* `exists_Ms_errB_le`: for every `r`, alphabet size `a`, node count `N` and `ε > 0` there are
  representative counts `Ms` with `errB Ms N r a ≤ ε` (the levels are chosen top-down: deeper
  levels need more representatives).

## Deviations from the paper

* **Unnormalized Gram, absolute accuracy.** The Gram entry is taken jointly with the event
  `parent state = y` (an arity-1 indicator factor) instead of conditioning on `y` by re-rooting.
  Accuracy of the inner procedure is therefore absolute, and Cauchy–Schwarz over the
  `|σ_r| + 1` parent states costs the factor `√(|σ_r| + 1)` (`Tapes.output_error_abs`). Since
  the hybrid alphabet at the next level has size `|σ| + (|σ| + 1) M`, the representative
  counts must grow with the depth of the arity recursion (`Ms` is indexed by the level;
  `exists_Ms_errB_le`). The paper's conditional version avoids this but needs exact rational
  conditioning; with `r` fixed, both give fixed powers of `E`.
* The recursion bottoms out at arity `1` (unary messages), not `0`, because of the indicator.
* No splitting into binary branching; block alphabets are `σ × (Fin N → Fin M)` as in
  `Tapes/Procedure.lean`; the hybrid forest keeps all `N` nodes. Exact real arithmetic, greedy
  minimizers by `Classical.choose`; **no cost model** (precision only).

## Calibration

As `Tapes/Arity.lean` notes, without a cost model the exact finite-sum Gram oracle already gives
error `N/√M` for every arity, so `arityOut_error` is not a stronger *precision* statement than
that baseline. What is new here is the structure the paper's running-time claim rests on: every
Gram entry used at level `r + 2` is the lower-level procedure applied to an explicitly
constructed Markov forest of the same size (`hybF`) and factors of arity `≤ r + 1`
(`gramTrue_eq_integralFactors`, `gramFs_arity_le`), so the recursion has `r` levels and ends in
unary message passing. The block alphabet `σ × (Fin N → Fin M)` inherited from
`Tapes/Procedure.lean` has size `|σ| M^N`; a polynomial-time version would restrict the indices
to the (at most two, after splitting) children.
-/

open Finset Function

set_option linter.unusedSectionVars false

namespace CriticalCounting.Integration.TapesGeneral

open CriticalCounting.Integration.Tapes

/-! ### Level `≤ 1`: unary messages -/

section Base

variable {N : ℕ} {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]

/-- The unary function at node `w`: the product of the factors reading exactly `{w}`. -/
noncomputable def unaryFn {K : ℕ} (fs : Fin K → Factor N σ) (w : Fin N) (s : σ) : ℝ :=
  ∏ k ∈ univ.filter (fun k => (fs k).supp = {w}), (fs k).φ (fun _ => s)

/-- The product of the constant factors (reading no node). -/
noncomputable def constPart {K : ℕ} (fs : Fin K → Factor N σ) : ℝ :=
  ∏ k ∈ univ.filter (fun k => (fs k).supp = ∅), (fs k).φ (fun _ => Classical.arbitrary σ)

/-- **Level `≤ 1`**: constants times ordinary upward messages. -/
noncomputable def unaryOut {K : ℕ} (T : MarkovForest N σ) (fs : Fin K → Factor N σ) : ℝ :=
  constPart fs * T.messages (unaryFn fs)

theorem factor_eq_unary (f : Factor N σ) (hf : f.arity ≤ 1) (x : Fin N → σ) :
    f.φ x = (if f.supp = ∅ then f.φ (fun _ => Classical.arbitrary σ) else 1) *
      ∏ w, (if f.supp = {w} then f.φ (fun _ => x w) else 1) := by
  have hc : f.supp.card = 0 ∨ f.supp.card = 1 := by unfold Factor.arity at hf; omega
  rcases hc with h | h
  · have h0 : f.supp = ∅ := Finset.card_eq_zero.1 h
    have e : ∀ w : Fin N, ¬ f.supp = {w} := fun w e => by
      rw [h0] at e; exact Finset.singleton_ne_empty w e.symm
    have e' : ∀ w : Fin N, (if f.supp = {w} then f.φ (fun _ => x w) else 1) = 1 :=
      fun w => if_neg (e w)
    rw [Finset.prod_congr rfl (fun w _ => e' w), Finset.prod_const_one, mul_one, if_pos h0]
    apply f.dependsOn
    intro i hi
    rw [h0] at hi; simp at hi
  · obtain ⟨w0, hw0⟩ := Finset.card_eq_one.1 h
    have e1 : ¬ f.supp = ∅ := by rw [hw0]; exact Finset.singleton_ne_empty w0
    have e2 : ∀ w, (f.supp = {w}) ↔ w0 = w := fun w => by
      rw [hw0, Finset.singleton_inj]
    simp only [e1, if_false, one_mul, e2]
    rw [Finset.prod_ite_eq univ w0 (fun w => f.φ (fun _ => x w))]
    simp only [Finset.mem_univ, if_true]
    apply f.dependsOn
    intro i hi
    rw [hw0] at hi
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hi
    subst hi
    rfl

theorem prodFactors_eq_unary {K : ℕ} (fs : Fin K → Factor N σ) (hfs : ∀ k, (fs k).arity ≤ 1)
    (x : Fin N → σ) : prodFactors fs x = constPart fs * ∏ w, unaryFn fs w (x w) := by
  unfold prodFactors constPart unaryFn
  rw [Finset.prod_congr rfl fun k _ => factor_eq_unary (fs k) (hfs k) x, Finset.prod_mul_distrib,
    Finset.prod_comm (s := univ) (t := univ)]
  congr 1
  · rw [Finset.prod_filter]
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [Finset.prod_filter]

/-- **The base level is exact**: for factors of arity `≤ 1`, `unaryOut T fs = E_T[∏ φ_k]`. -/
theorem integralFactors_eq_unaryOut {K : ℕ} (T : MarkovForest N σ) (fs : Fin K → Factor N σ)
    (hfs : ∀ k, (fs k).arity ≤ 1) : T.integralFactors fs = unaryOut T fs := by
  unfold MarkovForest.integralFactors unaryOut
  rw [← T.integral_unary (unaryFn fs)]
  unfold MarkovForest.integral
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [prodFactors_eq_unary fs hfs x]
  ring

end Base

/-! ### The recursion over the arity -/

/-- The cardinality of the hybrid alphabet. -/
theorem card_Hyb (σ : Type*) [Fintype σ] (M : ℕ) :
    Fintype.card (Hyb σ M) = Fintype.card σ + (Fintype.card σ + 1) * M := by
  simp [Hyb, Fintype.card_sum, Fintype.card_prod, Fintype.card_option]

/-- **The deterministic fixed-arity Markov integral** at level `r`, with `Ms j` greedy
representatives per node and parent state at level `j`. -/
noncomputable def arityOut (Ms : ℕ → ℕ) (hMs : ∀ j, 0 < Ms j) (r : ℕ) (σ : Type) [Fintype σ]
    [DecidableEq σ] [Nonempty σ] {N K : ℕ} (T : MarkovForest N σ) (fs : Fin K → Factor N σ) :
    ℝ :=
  match r with
  | 0 => unaryOut T fs
  | 1 => unaryOut T fs
  | r + 2 =>
    haveI : NeZero (Ms (r + 2)) := ⟨(hMs (r + 2)).ne'⟩
    T.output (M := Ms (r + 2))
      (fun t R y b b' => arityOut Ms hMs (r + 1) (Hyb σ (Ms (r + 2)))
        (hybF T (Ms (r + 2)) (t.val + 1)) (gramFs T fs t R y b b'))
      (prodFactors fs)

/-- The Gram oracle used at level `r + 2`: the level-`r + 1` procedure on the hybrid forest. -/
noncomputable def arityOracle (Ms : ℕ → ℕ) (hMs : ∀ j, 0 < Ms j) (r : ℕ) {σ : Type} [Fintype σ]
    [DecidableEq σ] [Nonempty σ] {N K : ℕ} (T : MarkovForest N σ) (fs : Fin K → Factor N σ)
    [NeZero (Ms (r + 2))] : GramOracle N σ (Ms (r + 2)) :=
  fun t R y b b' => arityOut Ms hMs (r + 1) (Hyb σ (Ms (r + 2)))
    (hybF T (Ms (r + 2)) (t.val + 1)) (gramFs T fs t R y b b')

theorem arityOut_zero (Ms : ℕ → ℕ) (hMs : ∀ j, 0 < Ms j) (σ : Type) [Fintype σ]
    [DecidableEq σ] [Nonempty σ] {N K : ℕ} (T : MarkovForest N σ) (fs : Fin K → Factor N σ) :
    arityOut Ms hMs 0 σ T fs = unaryOut T fs := rfl

theorem arityOut_one (Ms : ℕ → ℕ) (hMs : ∀ j, 0 < Ms j) (σ : Type) [Fintype σ]
    [DecidableEq σ] [Nonempty σ] {N K : ℕ} (T : MarkovForest N σ) (fs : Fin K → Factor N σ) :
    arityOut Ms hMs 1 σ T fs = unaryOut T fs := rfl

theorem arityOut_add_two (Ms : ℕ → ℕ) (hMs : ∀ j, 0 < Ms j) (r : ℕ) (σ : Type) [Fintype σ]
    [DecidableEq σ] [Nonempty σ] {N K : ℕ} (T : MarkovForest N σ) (fs : Fin K → Factor N σ)
    [NeZero (Ms (r + 2))] :
    arityOut Ms hMs (r + 2) σ T fs =
      T.output (M := Ms (r + 2)) (arityOracle Ms hMs r T fs) (prodFactors fs) := rfl

/-- The error bound of the level-`r` procedure on `N` nodes over an alphabet of size `a`. -/
noncomputable def errB (Ms : ℕ → ℕ) (N : ℕ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | 1, _ => 0
  | r + 2, a => N * (1 / √(Ms (r + 2) : ℝ) +
      √(6 * errB Ms N (r + 1) (a + (a + 1) * Ms (r + 2))) * √((a : ℝ) + 1))

theorem errB_nonneg (Ms : ℕ → ℕ) (N : ℕ) : ∀ r a, 0 ≤ errB Ms N r a
  | 0, _ => le_rfl
  | 1, _ => le_rfl
  | r + 2, a => by simp only [errB]; positivity

theorem errB_two (Ms : ℕ → ℕ) (N a : ℕ) : errB Ms N 2 a = N / √(Ms 2 : ℝ) := by
  simp [errB, div_eq_mul_inv]

/-- **Error of the fixed-arity Markov integral.** If every factor has arity `≤ r`, the
level-`r` procedure is within `errB Ms N r |σ|` of `E_T[∏_k φ_k]`. -/
theorem arityOut_error (Ms : ℕ → ℕ) (hMs : ∀ j, 0 < Ms j) (r : ℕ) :
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] [Nonempty σ] {N K : ℕ} (T : MarkovForest N σ)
      (fs : Fin K → Factor N σ), (∀ k, (fs k).arity ≤ r) →
      |arityOut Ms hMs r σ T fs - T.integralFactors fs| ≤ errB Ms N r (Fintype.card σ) := by
  match r with
  | 0 =>
    intro σ _ _ _ N K T fs hfs
    rw [arityOut_zero, ← integralFactors_eq_unaryOut T fs fun k => (hfs k).trans (Nat.zero_le 1)]
    simp [errB]
  | 1 =>
    intro σ _ _ _ N K T fs hfs
    rw [arityOut_one, ← integralFactors_eq_unaryOut T fs hfs]
    simp [errB]
  | r + 2 =>
    intro σ _ _ _ N K T fs hfs
    have : NeZero (Ms (r + 2)) := ⟨(hMs (r + 2)).ne'⟩
    have hO : T.OracleAccurateAbs fs (arityOracle Ms hMs r T fs)
        (errB Ms N (r + 1) (Fintype.card σ + (Fintype.card σ + 1) * Ms (r + 2))) := by
      intro t R y
      refine ⟨1, zero_le_one, fun b b' => ?_⟩
      rw [one_mul, gramTrue_eq_integralFactors]
      have ih := arityOut_error Ms hMs (r + 1) (Hyb σ (Ms (r + 2)))
        (hybF T (Ms (r + 2)) (t.val + 1)) (gramFs T fs t R y b b')
        (gramFs_arity_le T fs t R y b b' (by omega) hfs)
      rw [card_Hyb] at ih
      exact ih
    rw [arityOut_add_two]
    have h := T.output_error_abs fs (arityOracle Ms hMs r T fs) hO
    simp only [errB]
    exact h

/-! ### The bound can be made small -/

theorem errB_congr {Ms Ms' : ℕ → ℕ} (N : ℕ) :
    ∀ r a, (∀ j ≤ r, Ms j = Ms' j) → errB Ms N r a = errB Ms' N r a
  | 0, _, _ => rfl
  | 1, _, _ => rfl
  | r + 2, a, h => by
    simp only [errB]
    rw [h (r + 2) le_rfl, errB_congr N (r + 1) _ (fun j hj => h j (by omega))]

/-- **Non-vacuity.** For every level `r`, alphabet size `a`, node count `N` and `ε > 0`, the
representative counts can be chosen (top-down over the levels) so that `errB Ms N r a ≤ ε`. -/
theorem exists_Ms_errB_le (N : ℕ) :
    ∀ (r a : ℕ) (ε : ℝ), 0 < ε → ∃ Ms : ℕ → ℕ, (∀ j, 0 < Ms j) ∧ errB Ms N r a ≤ ε
  | 0, _, ε, hε => ⟨fun _ => 1, fun _ => one_pos, by simp [errB, hε.le]⟩
  | 1, _, ε, hε => ⟨fun _ => 1, fun _ => one_pos, by simp [errB, hε.le]⟩
  | r + 2, a, ε, hε => by
    -- the number of representatives at the top level
    set M : ℕ := ⌈(2 * (N : ℝ) / ε) ^ 2⌉₊ + 1 with hM
    have hMpos : 0 < M := Nat.succ_pos _
    have hMR : (0 : ℝ) < M := by exact_mod_cast hMpos
    -- the accuracy needed from the level below
    set c : ℝ := ε / (2 * ((N : ℝ) + 1) * √((a : ℝ) + 1)) with hc
    have hsa : 0 < √((a : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have hcpos : 0 < c := by positivity
    obtain ⟨Ms', hMs', hle⟩ := exists_Ms_errB_le N (r + 1) (a + (a + 1) * M) (c ^ 2 / 6)
      (by positivity)
    refine ⟨Function.update Ms' (r + 2) M, fun j => ?_, ?_⟩
    · by_cases hj : j = r + 2
      · subst hj; simp [hMpos]
      · simp [hj, hMs' j]
    · have hcong : errB (Function.update Ms' (r + 2) M) N (r + 1) (a + (a + 1) * M) =
          errB Ms' N (r + 1) (a + (a + 1) * M) :=
        errB_congr N (r + 1) _ (fun j hj => by
          have : j ≠ r + 2 := by omega
          simp [this])
      simp only [errB, Function.update_self, hcong]
      -- the two halves
      have h1 : (N : ℝ) * (1 / √(M : ℝ)) ≤ ε / 2 := by
        have hsM : 2 * (N : ℝ) / ε ≤ √(M : ℝ) := by
          refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
          have : (2 * (N : ℝ) / ε) ^ 2 ≤ ⌈(2 * (N : ℝ) / ε) ^ 2⌉₊ := Nat.le_ceil _
          rw [hM]; push_cast; linarith
        have hsMpos : 0 < √(M : ℝ) := Real.sqrt_pos.2 hMR
        rw [mul_one_div, div_le_iff₀ hsMpos]
        have := mul_le_mul_of_nonneg_left hsM (show 0 ≤ ε / 2 by positivity)
        calc (N : ℝ) = ε / 2 * (2 * N / ε) := by field_simp
          _ ≤ ε / 2 * √(M : ℝ) := this
      have h2 : (N : ℝ) * (√(6 * errB Ms' N (r + 1) (a + (a + 1) * M)) * √((a : ℝ) + 1)) ≤
          ε / 2 := by
        have hs : √(6 * errB Ms' N (r + 1) (a + (a + 1) * M)) ≤ c := by
          calc √(6 * errB Ms' N (r + 1) (a + (a + 1) * M)) ≤ √(6 * (c ^ 2 / 6)) :=
                Real.sqrt_le_sqrt (by linarith)
            _ = c := by rw [show 6 * (c ^ 2 / 6) = c ^ 2 by ring, Real.sqrt_sq hcpos.le]
        calc (N : ℝ) * (√(6 * errB Ms' N (r + 1) (a + (a + 1) * M)) * √((a : ℝ) + 1))
            ≤ (N : ℝ) * (c * √((a : ℝ) + 1)) := by gcongr
          _ = ε / 2 * ((N : ℝ) / ((N : ℝ) + 1)) := by
              rw [hc]; field_simp
          _ ≤ ε / 2 * 1 := by
              gcongr
              rw [div_le_one (by positivity)]; linarith
          _ = ε / 2 := mul_one _
      calc (N : ℝ) * (1 / √(M : ℝ) + √(6 * errB Ms' N (r + 1) (a + (a + 1) * M)) *
            √((a : ℝ) + 1))
          = (N : ℝ) * (1 / √(M : ℝ)) +
            (N : ℝ) * (√(6 * errB Ms' N (r + 1) (a + (a + 1) * M)) * √((a : ℝ) + 1)) := by ring
        _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
        _ = ε := by ring

end CriticalCounting.Integration.TapesGeneral
