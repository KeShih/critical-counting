import CritFPTAS.SCTransportStmts
import CritFPTAS.SCTransportN_res
import CritFPTAS.SCProbMaximal
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# SC-TRANSPORT-A node [Q5L] `q5_lp`: proof

The statement of `q5_lp_proof` is verbatim the frozen node `SCTransport.q5_lp`
(`SCTransportNodes.lean:366`, sha `bc8fbc2d…`, statement-review round 1), and `q5_lp_stmt` restates
it as `Q5LStmt d` (`SCTransportStmts.lean`, sha `3357c281…`); the file checks
`Q5LStmt d = (frozen text)` by `rfl`. No `may_assume` hypotheses. Source, transport.md §3: "For a
stationary walk `X`, the conditional means of `f(X_0)` given its future starting at time `j` are
`P₀^j f(X_j)`. Apply the reverse martingale maximal inequality and condition back on `X_0` to
handle `P₀^{2j}`, and repeat for `P₀f` for the odd times."

Imports only sorry-free modules: `SCTransportStmts` (hence `SCTransportDefs`), the proved round-0
node file `SCTransportN_res` (the `P₀` facts), the root module `SCProbMaximal` and Mathlib.

Proof (`C = 2 (s/(s−1))^s`, `c = (s/(s−1))^s`):
* `SCProb.maximal` with `A = P₀` (nonnegative, row sums one, column sums one by symmetry) and
  `A^j Aᵀ^j = P₀^{2j}` gives `Σ_x (max_{j≤K} P₀^{2j} h(x))^s ≤ c Σ h^s` for `h = f` and `h = P₀f`;
* Jensen (`Real.rpow_arith_mean_le_arith_mean_rpow`) and the column sums give
  `Σ (P₀f)^s ≤ Σ f^s` (`holdP0_mulVec_rpow_sum_le`);
* every `P₀^k f`, `k ≤ K`, is `P₀^{2j} f` or `P₀^{2j}(P₀f)` with `j ≤ K`, and
  `(max a b)^s ≤ a^s + b^s` (`max_rpow_le_add`);
* passage to `Mf = ⨆_k P₀^k f`: for `0 ≤ t < 1` pick `k_x` with `t·Mf(x) ≤ P₀^{k_x} f(x)`
  (`exists_lt_of_lt_ciSup`), take `K = max_x k_x`, get `t^s Σ (Mf)^s ≤ C Σ f^s`, and let
  `t^s → 1` (by contradiction with `t = u^{1/s}`).

Reused: `SCProb.maximal` (root), `holdP0_nonneg`, `holdP0_rowsum`, `holdP0_symm`,
`holdP0_transpose`, `holdP0_pow_nonneg`, `holdP0_pow_rowsum` (`SCTransportN_res`); the boundedness
argument for `⨆` follows `q5_energy_proof` (`SCTransportN_q5e`); Mathlib
`Real.rpow_arith_mean_le_arith_mean_rpow`, `exists_lt_of_lt_ciSup`, `Real.mul_rpow`,
`Real.rpow_inv_rpow`, `Real.rpow_lt_one`, `Finset.le_sup'`, `Finset.le_sup`, `Nat.even_or_odd'`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCTransport

open Finset Matrix

namespace Q5LAux

/-- `(max a b)^s ≤ a^s + b^s` for `a, b ≥ 0` (`Real.rpow`, any real `s`). -/
lemma max_rpow_le_add {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    max a b ^ s ≤ a ^ s + b ^ s := by
  have ha' := Real.rpow_nonneg ha s
  have hb' := Real.rpow_nonneg hb s
  rcases le_total a b with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}

/-- Column sums of `P₀` are one (symmetry). -/
lemma holdP0_colsum (y : V) : ∑ x, SCGen.holdP0 G d x y = 1 := by
  rw [Finset.sum_congr rfl fun x _ => holdP0_symm G x y]
  exact holdP0_rowsum G y

/-- Jensen for the doubly stochastic `P₀`: `Σ_x ((P₀f)(x))^s ≤ Σ_x f(x)^s` for `f ≥ 0`, `s ≥ 1`. -/
lemma holdP0_mulVec_rpow_sum_le (hdeg : ∀ v, G.degree v ≤ d + 1) (f : V → ℝ)
    (hf : ∀ x, 0 ≤ f x) {s : ℝ} (hs : 1 ≤ s) :
    ∑ x, ((SCGen.holdP0 G d *ᵥ f) x) ^ s ≤ ∑ x, f x ^ s := by
  calc ∑ x, ((SCGen.holdP0 G d *ᵥ f) x) ^ s
      ≤ ∑ x, ∑ y, SCGen.holdP0 G d x y * f y ^ s := by
        refine Finset.sum_le_sum fun x _ => ?_
        simp only [Matrix.mulVec, dotProduct]
        exact Real.rpow_arith_mean_le_arith_mean_rpow univ (SCGen.holdP0 G d x) f
          (fun y _ => holdP0_nonneg G hdeg x y) (holdP0_rowsum G x) (fun y _ => hf y) hs
    _ = ∑ y, (∑ x, SCGen.holdP0 G d x y) * f y ^ s := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ x, f x ^ s := by
        exact Finset.sum_congr rfl fun y _ => by rw [holdP0_colsum G y, one_mul]

/-- `P₀^j (P₀ᵀ)^j = P₀^{2j}`. -/
lemma holdP0_pow_mul_transpose_pow (j : ℕ) :
    SCGen.holdP0 G d ^ j * (SCGen.holdP0 G d)ᵀ ^ j = SCGen.holdP0 G d ^ (2 * j) := by
  rw [holdP0_transpose G, ← pow_add, two_mul]

end Q5LAux

set_option linter.unusedVariables false in
open Q5LAux in
/-- **[Q5L]** (proof of the frozen node `q5_lp`; transport.md §3: "Apply the reverse martingale
maximal inequality and condition back on `X_0` to handle `P₀^{2j}`, and repeat for `P₀f` for the
odd times."). The constant is `C = 2 (s/(s−1))^s`. -/
theorem q5_lp_proof {d : ℕ} (hd : 2 ≤ d) (s : ℝ) (hs : 1 < s) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ f : V → ℝ, (∀ x, 0 ≤ f x) →
        ∑ x, maxFn G d f x ^ s ≤ C * ∑ x, f x ^ s := by
  set c : ℝ := (s / (s - 1)) ^ s with hc
  have hs1 : 0 < s - 1 := by linarith
  have hc0 : 0 ≤ c := Real.rpow_nonneg (div_nonneg (by linarith) hs1.le) s
  refine ⟨2 * c, by positivity, fun V _ _ G _ hdeg f hf => ?_⟩
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  set P := SCGen.holdP0 G d with hP
  -- boundedness of the powers: `(P^k f)(x) ≤ Σ |f|` (as in `q5_energy_proof`)
  obtain ⟨Mx, hMx⟩ : ∃ Mx : ℝ, ∀ y, f y ≤ Mx := ⟨∑ y, |f y|, fun y =>
    (le_abs_self (f y)).trans (Finset.single_le_sum (fun z _ => abs_nonneg (f z)) (mem_univ y))⟩
  have hpow_le : ∀ k x, ((P ^ k) *ᵥ f) x ≤ Mx := by
    intro k x
    simp only [Matrix.mulVec, dotProduct]
    calc ∑ y, (P ^ k) x y * f y ≤ ∑ y, (P ^ k) x y * Mx :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hMx y)
            (holdP0_pow_nonneg G hdeg k x y)
      _ = Mx := by rw [← Finset.sum_mul, holdP0_pow_rowsum G k x, one_mul]
  have hbdd : ∀ x, BddAbove (Set.range fun k : ℕ => ((P ^ k) *ᵥ f) x) := fun x =>
    ⟨Mx, by rintro _ ⟨k, rfl⟩; exact hpow_le k x⟩
  have hmdef : ∀ x, maxFn G d f x = ⨆ k : ℕ, ((P ^ k) *ᵥ f) x := fun x => rfl
  have hm_ge : ∀ x, f x ≤ maxFn G d f x := by
    intro x
    have h0 := le_ciSup (hbdd x) 0
    have e : ((P ^ 0) *ᵥ f) x = f x := by simp
    rw [e] at h0
    rw [hmdef]
    exact h0
  have hm0 : ∀ x, 0 ≤ maxFn G d f x := fun x => (hf x).trans (hm_ge x)
  -- the doubly stochastic facts for `SCProb.maximal`
  have hA0 : ∀ i j, 0 ≤ P i j := fun i j => holdP0_nonneg G hdeg i j
  have hrow : ∀ i, ∑ j, P i j = 1 := fun i => holdP0_rowsum G i
  have hcol : ∀ j, ∑ i, P i j = 1 := fun j => holdP0_colsum G j
  have hPf : ∀ x, 0 ≤ (P *ᵥ f) x := fun x =>
    Finset.sum_nonneg fun y _ => mul_nonneg (hA0 x y) (hf y)
  have hJ : ∑ x, ((P *ᵥ f) x) ^ s ≤ ∑ x, f x ^ s :=
    holdP0_mulVec_rpow_sum_le G hdeg f hf hs.le
  -- the finite-horizon bound, for every `0 ≤ t < 1`
  have hmain : ∀ t : ℝ, 0 ≤ t → t < 1 →
      t ^ s * ∑ x, maxFn G d f x ^ s ≤ 2 * c * ∑ x, f x ^ s := by
    intro t ht0 ht1
    have hchoose : ∀ x, ∃ k : ℕ, t * maxFn G d f x ≤ ((P ^ k) *ᵥ f) x := by
      intro x
      rcases (hm0 x).eq_or_lt with h | h
      · refine ⟨0, ?_⟩
        rw [← h, mul_zero]
        simpa using hf x
      · have hlt : t * maxFn G d f x < ⨆ k : ℕ, ((P ^ k) *ᵥ f) x := by
          rw [← hmdef]
          exact mul_lt_of_lt_one_left h ht1
        obtain ⟨k, hk⟩ := exists_lt_of_lt_ciSup hlt
        exact ⟨k, hk.le⟩
    choose k hk using hchoose
    set K : ℕ := univ.sup k with hK
    have hmax := SCProb.maximal P hA0 hrow hcol hs f hf K
    have hmax' := SCProb.maximal P hA0 hrow hcol hs (P *ᵥ f) hPf K
    set a : V → ℝ := fun v => (range (K + 1)).sup' nonempty_range_add_one
      (fun j => ((P ^ j * Pᵀ ^ j) *ᵥ f) v) with ha
    set b : V → ℝ := fun v => (range (K + 1)).sup' nonempty_range_add_one
      (fun j => ((P ^ j * Pᵀ ^ j) *ᵥ (P *ᵥ f)) v) with hb
    have h0mem : (0 : ℕ) ∈ range (K + 1) := mem_range.2 (Nat.succ_pos K)
    have ha0 : ∀ v, 0 ≤ a v := fun v => by
      refine le_trans ?_ (Finset.le_sup' (fun j => ((P ^ j * Pᵀ ^ j) *ᵥ f) v) h0mem)
      simpa using hf v
    have hb0 : ∀ v, 0 ≤ b v := fun v => by
      refine le_trans ?_ (Finset.le_sup' (fun j => ((P ^ j * Pᵀ ^ j) *ᵥ (P *ᵥ f)) v) h0mem)
      simpa using hPf v
    -- every `P^{k_x} f (x)` is below `max (a x) (b x)`
    have hpt : ∀ x, t * maxFn G d f x ≤ max (a x) (b x) := by
      intro x
      refine (hk x).trans ?_
      have hkK : k x ≤ K := Finset.le_sup (f := k) (mem_univ x)
      obtain ⟨j, hj | hj⟩ := Nat.even_or_odd' (k x)
      · have hjm : j ∈ range (K + 1) := mem_range.2 (by omega)
        have e : ((P ^ k x) *ᵥ f) x = ((P ^ j * Pᵀ ^ j) *ᵥ f) x := by
          rw [hj, hP, holdP0_pow_mul_transpose_pow G j]
        rw [e]
        exact le_trans (Finset.le_sup' (fun j => ((P ^ j * Pᵀ ^ j) *ᵥ f) x) hjm)
          (le_max_left _ _)
      · have hjm : j ∈ range (K + 1) := mem_range.2 (by omega)
        have e : ((P ^ k x) *ᵥ f) x = ((P ^ j * Pᵀ ^ j) *ᵥ (P *ᵥ f)) x := by
          rw [hj, Matrix.mulVec_mulVec, hP, holdP0_pow_mul_transpose_pow G j, ← pow_succ]
        rw [e]
        exact le_trans (Finset.le_sup' (fun j => ((P ^ j * Pᵀ ^ j) *ᵥ (P *ᵥ f)) x) hjm)
          (le_max_right _ _)
    calc t ^ s * ∑ x, maxFn G d f x ^ s = ∑ x, (t * maxFn G d f x) ^ s := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => (Real.mul_rpow ht0 (hm0 x)).symm
      _ ≤ ∑ x, (max (a x) (b x)) ^ s := Finset.sum_le_sum fun x _ =>
          Real.rpow_le_rpow (mul_nonneg ht0 (hm0 x)) (hpt x) (by linarith)
      _ ≤ ∑ x, (a x ^ s + b x ^ s) := Finset.sum_le_sum fun x _ =>
          max_rpow_le_add (ha0 x) (hb0 x)
      _ = ∑ x, a x ^ s + ∑ x, b x ^ s := Finset.sum_add_distrib
      _ ≤ c * ∑ x, f x ^ s + c * ∑ x, ((P *ᵥ f) x) ^ s := add_le_add hmax hmax'
      _ ≤ c * ∑ x, f x ^ s + c * ∑ x, f x ^ s := by gcongr
      _ = 2 * c * ∑ x, f x ^ s := by ring
  -- let `t^s → 1`
  set S := ∑ x, maxFn G d f x ^ s with hS
  set B := 2 * c * ∑ x, f x ^ s with hB
  have hB0 : 0 ≤ B := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun x _ => Real.rpow_nonneg (hf x) s)
  by_contra hlt'
  have hlt : B < S := not_le.1 hlt'
  have hSpos : 0 < S := lt_of_le_of_lt hB0 hlt
  have hBS : B / S < 1 := (div_lt_one hSpos).2 hlt
  have hBS0 : 0 ≤ B / S := div_nonneg hB0 hSpos.le
  set u : ℝ := (B / S + 1) / 2 with hu
  have hu0 : 0 ≤ u := by rw [hu]; linarith
  have hu1 : u < 1 := by rw [hu]; linarith
  have huB : B / S < u := by rw [hu]; linarith
  have hsne : s ≠ 0 := by linarith
  have ht0 : 0 ≤ u ^ s⁻¹ := Real.rpow_nonneg hu0 _
  have ht1 : u ^ s⁻¹ < 1 := Real.rpow_lt_one hu0 hu1 (inv_pos.2 (by linarith))
  have h := hmain (u ^ s⁻¹) ht0 ht1
  rw [Real.rpow_inv_rpow hu0 hsne] at h
  have : B < u * S := (div_lt_iff₀ hSpos).1 huB
  linarith

/-- **[Q5L]** in the Prop form `Q5LStmt d` (`SCTransportStmts.lean`). -/
theorem q5_lp_stmt {d : ℕ} (hd : 2 ≤ d) : Q5LStmt d := fun s hs => q5_lp_proof hd s hs

set_option linter.unusedVariables false in
/-- `Q5LStmt d` is the frozen text of `q5_lp` (`SCTransportNodes.lean:366`) after `{d} (hd)`. -/
example (d : ℕ) : Q5LStmt d = ∀ (s : ℝ) (hs : 1 < s), ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ f : V → ℝ, (∀ x, 0 ≤ f x) →
        ∑ x, maxFn G d f x ^ s ≤ C * ∑ x, f x ^ s := rfl

end SCTransport
end CritFPTAS
