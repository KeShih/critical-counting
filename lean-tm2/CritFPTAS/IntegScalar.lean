import CritFPTAS.IntegDefs
import CritFPTAS.Reuse
import CriticalCounting.Walks.Average
import Mathlib.Analysis.Complex.Basic

/-!
# Deterministic integration §1: the scalar calculation (I10) and the multiplier extension (I11)

Source: `proof/integration.md` §1 (lines 7–29).

* `ScalarProblem` / `scalarIntegral`: `m` independent letters with finite rational laws, a
  time-dependent deterministic automaton of `D` states, a record emitted at each step, and unary
  and pair tables of modulus `≤ 1`; the quantity (I10) is `E ∏_i a_i(r_i) ∏_{i<j} b_{ij}(r_i, r_j)`.
* `scalar_integral_poly` **(I10)**: it is approximable to additive error `η` by a rational complex
  number in time polynomial in `m, D, 1/η` (and the alphabet/record sizes).  The construction is the
  per-state herding of `CriticalCounting.Walks.herd` followed by finite-state Gram summation; the
  herding error `M^{-1/2}` with `M = ⌈4(m+1)²/η²⌉` is `herd_mean_error` below.
* `scalar_integral_multiplier_poly` **(I11)**: the same with the extra multiplier
  `(1+α)^N 1_{N ≤ J₀}`, by Fourier inversion on a cyclic group; the total absolute Fourier
  coefficient per count is at most `(1+J₀)(1+α)^{J₀}` (`multiplier_coeff_bound`).

Proved leaves here: `herd_mean_error` (the `M^{-1/2}` deterministic-averaging bound, a wrapper of
`norm_herd_sub_le`), `dft_coeff_l1_le` (the finite-DFT `ℓ¹`-coefficient bound `‖ĝ‖₁ ≤ ‖g‖₁`),
`geom_pow_sum_le` and `multiplier_coeff_bound` (the (I11) coefficient bound).
-/

namespace CritFPTAS

open Finset CriticalCounting.Ising.Cost
open scoped RealInnerProductSpace

/-! ## The herding (deterministic averaging) error of §1 -/

/-- **Herding error of §1** (`proof/integration.md` line 21: "a fresh draw increases its expected
squared norm by at most one, so the deterministic average has error at most `M^{-1/2}`").  For
candidates `v i` in the unit ball of a real inner product space and a probability weight `w`, the
greedy average `CriticalCounting.Walks.herd` of `M ≥ 1` candidates approximates the mean
`∑ w_i v_i` to error `1/√M` in norm.  A wrapper of `CriticalCounting.Walks.norm_herd_sub_le`. -/
theorem herd_mean_error {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {s : ℕ}
    (M : ℕ) (hM : 1 ≤ M) (w : Fin s → ℚ) (K : Fin s → Fin s → ℚ) (v : Fin s → E)
    (hv : ∀ i, ‖v i‖ ≤ 1) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hK : ∀ i j, (K i j : ℝ) = ⟪v i, v j⟫) :
    ‖(M : ℝ)⁻¹ • ((CriticalCounting.Walks.herd M w K).map v).sum - ∑ i, (w i : ℝ) • v i‖ ≤
      1 / Real.sqrt (M : ℝ) :=
  CriticalCounting.Walks.norm_herd_sub_le M hM w K v hv hw0 hw1 hK

/-! ## The finite discrete Fourier `ℓ¹` bound (for (I11)) -/

/-- **DFT coefficient `ℓ¹` bound.**  If `c k = Q⁻¹ ∑_n g n · ζ k n` with every character value of
modulus `≤ 1` (`‖ζ k n‖ ≤ 1`) and `Q ≥ 1`, then `∑_k ‖c k‖ ≤ ∑_n ‖g n‖`.  This is the standard
`‖ĝ‖₁ ≤ ‖g‖₁` bound used in Fourier inversion (`proof/integration.md` line 27). -/
theorem dft_coeff_l1_le {Q : ℕ} (hQ : 1 ≤ Q) (g : Fin Q → ℂ) (ζ : Fin Q → Fin Q → ℂ)
    (hζ : ∀ k n, ‖ζ k n‖ ≤ 1) (c : Fin Q → ℂ)
    (hc : ∀ k, c k = (Q : ℂ)⁻¹ * ∑ n, g n * ζ k n) :
    ∑ k, ‖c k‖ ≤ ∑ n, ‖g n‖ := by
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hnormQ : ‖(Q : ℂ)⁻¹‖ = (Q : ℝ)⁻¹ := by rw [norm_inv, Complex.norm_natCast]
  have hcoef : ∀ k, ‖c k‖ ≤ (Q : ℝ)⁻¹ * ∑ n, ‖g n‖ := by
    intro k
    rw [hc, norm_mul, hnormQ]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ‖∑ n, g n * ζ k n‖ ≤ ∑ n, ‖g n * ζ k n‖ := norm_sum_le _ _
      _ = ∑ n, ‖g n‖ * ‖ζ k n‖ := by simp_rw [norm_mul]
      _ ≤ ∑ n, ‖g n‖ * 1 :=
          Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (hζ k n) (norm_nonneg _)
      _ = ∑ n, ‖g n‖ := by simp
  calc ∑ k, ‖c k‖ ≤ ∑ _k : Fin Q, (Q : ℝ)⁻¹ * ∑ n, ‖g n‖ := Finset.sum_le_sum fun k _ => hcoef k
    _ = (Q : ℝ) * ((Q : ℝ)⁻¹ * ∑ n, ‖g n‖) := by rw [Finset.sum_const]; simp
    _ = ∑ n, ‖g n‖ := by field_simp

/-- A geometric partial sum is bounded by its largest term times the count: for `α ≥ 0`,
`∑_{N=0}^{J₀} (1+α)^N ≤ (J₀+1)(1+α)^{J₀}`. -/
theorem geom_pow_sum_le (α : ℝ) (hα : 0 ≤ α) (J₀ : ℕ) :
    ∑ N ∈ range (J₀ + 1), (1 + α) ^ N ≤ (J₀ + 1 : ℝ) * (1 + α) ^ J₀ := by
  have hmax : ∀ N ∈ range (J₀ + 1), (1 + α) ^ N ≤ (1 + α) ^ J₀ := by
    intro N hN
    exact pow_le_pow_right₀ (by linarith) (by simpa [Nat.lt_succ_iff] using hN)
  calc ∑ N ∈ range (J₀ + 1), (1 + α) ^ N ≤ ∑ _N ∈ range (J₀ + 1), (1 + α) ^ J₀ :=
        Finset.sum_le_sum hmax
    _ = (J₀ + 1 : ℝ) * (1 + α) ^ J₀ := by rw [Finset.sum_const, card_range]; ring

/-- **(I11) coefficient bound** (`proof/integration.md` line 27: "total absolute coefficient at most
`(1+J₀)(1+α)^{J₀}` per count").  If `g : Fin Q → ℂ` is supported on at most the first `J₀+1` indices
and `‖g n‖ ≤ (1+α)^{J₀}` there, then its Fourier coefficients `c k = Q⁻¹ ∑ g ζ` (unit-modulus
characters) have `∑_k ‖c k‖ ≤ (1+J₀)(1+α)^{J₀}`. -/
theorem multiplier_coeff_bound {Q : ℕ} (hQ : 1 ≤ Q) (α : ℝ) (hα : 0 ≤ α) (J₀ : ℕ)
    (g : Fin Q → ℂ) (hsupp : ∀ n : Fin Q, J₀ < (n : ℕ) → g n = 0)
    (hbdd : ∀ n : Fin Q, ‖g n‖ ≤ (1 + α) ^ J₀) (ζ : Fin Q → Fin Q → ℂ) (hζ : ∀ k n, ‖ζ k n‖ ≤ 1)
    (c : Fin Q → ℂ) (hc : ∀ k, c k = (Q : ℂ)⁻¹ * ∑ n, g n * ζ k n) :
    ∑ k, ‖c k‖ ≤ (J₀ + 1 : ℝ) * (1 + α) ^ J₀ := by
  refine (dft_coeff_l1_le hQ g ζ hζ c hc).trans ?_
  have hpow0 : (0 : ℝ) ≤ (1 + α) ^ J₀ := by positivity
  have hcard : (univ.filter (fun n : Fin Q => (n : ℕ) ≤ J₀)).card ≤ J₀ + 1 := by
    calc (univ.filter (fun n : Fin Q => (n : ℕ) ≤ J₀)).card ≤ (Finset.range (J₀ + 1)).card :=
          Finset.card_le_card_of_injOn (fun n => (n : ℕ))
            (fun n hn => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hn).2))
            (fun a _ b _ h => Fin.val_injective h)
      _ = J₀ + 1 := by simp
  have hsub : ∑ n, ‖g n‖ = ∑ n ∈ univ.filter (fun n : Fin Q => (n : ℕ) ≤ J₀), ‖g n‖ := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro n _ hn
    simp only [mem_filter, mem_univ, true_and, not_le] at hn
    rw [hsupp n hn, norm_zero]
  rw [hsub]
  calc ∑ n ∈ univ.filter (fun n : Fin Q => (n : ℕ) ≤ J₀), ‖g n‖
      ≤ ∑ _n ∈ univ.filter (fun n : Fin Q => (n : ℕ) ≤ J₀), (1 + α) ^ J₀ :=
        Finset.sum_le_sum fun n _ => hbdd n
    _ = ((univ.filter (fun n : Fin Q => (n : ℕ) ≤ J₀)).card : ℝ) * (1 + α) ^ J₀ := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (J₀ + 1 : ℝ) * (1 + α) ^ J₀ := by
        apply mul_le_mul_of_nonneg_right _ hpow0
        exact_mod_cast hcard

/-! ## The scalar integral (I10) and its multiplier extension (I11) -/

/-- A finite-state scalar integration problem of `proof/integration.md` §1: `m` positions with a
finite alphabet `A` and rational laws, a deterministic time-dependent automaton on `D` states, a
record emitted at each step into a finite type `R`, and unary/pair tables of modulus `≤ 1`. -/
structure ScalarProblem (m D : ℕ) (A R : Type) [Fintype A] [Fintype R] where
  law : ℕ → A → ℚ
  law_nonneg : ∀ i a, 0 ≤ law i a
  law_sum : ∀ i, ∑ a, law i a = 1
  trans : ℕ → Fin D → A → Fin D
  init : Fin D
  emit : ℕ → Fin D → A → R
  unary : ℕ → R → ℂ
  pair : ℕ → ℕ → R → R → ℂ
  unary_bdd : ∀ i x, ‖unary i x‖ ≤ 1
  pair_bdd : ∀ i j x y, ‖pair i j x y‖ ≤ 1

namespace ScalarProblem

variable {m D : ℕ} {A R : Type} [Fintype A] [Fintype R]

/-- The automaton state before reading position `k`, on the letter tuple `a`. -/
def stateAt (sp : ScalarProblem m D A R) (a : Fin m → A) : ℕ → Fin D
  | 0 => sp.init
  | k + 1 => if h : k < m then sp.trans k (sp.stateAt a k) (a ⟨k, h⟩) else sp.stateAt a k

/-- The record emitted at position `i` on the tuple `a`. -/
def recAt (sp : ScalarProblem m D A R) (a : Fin m → A) (i : Fin m) : R :=
  sp.emit i (sp.stateAt a i) (a i)

/-- **(I10)**: the scalar integral `E ∏_i a_i(r_i) ∏_{i<j} b_{ij}(r_i, r_j)` under the product law. -/
noncomputable def scalarIntegral (sp : ScalarProblem m D A R) : ℂ :=
  ∑ a : Fin m → A, (∏ i : Fin m, ((sp.law i (a i) : ℚ) : ℂ)) *
    (∏ i : Fin m, sp.unary i (sp.recAt a i)) *
    (∏ i : Fin m, ∏ j ∈ univ.filter (fun j => i < j), sp.pair i j (sp.recAt a i) (sp.recAt a j))

end ScalarProblem

/-- Interpret a rational pair as a complex number (realification of the rational-entry output). -/
def ofRatPair (p : ℚ × ℚ) : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * Complex.I

-- `scalar_integral_poly` (superseded legacy statement) was moved verbatim to `lean/LegacyStated.lean`
-- on 2026-12-23; it is outside the root import closure (see that file's header).

-- `scalar_integral_multiplier_poly` (superseded legacy statement) was moved verbatim to `lean/LegacyStated.lean`
-- on 2026-12-23; it is outside the root import closure (see that file's header).

end CritFPTAS
