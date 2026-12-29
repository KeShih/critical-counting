import CritFPTAS.SCClkRowsDefsStmt
import CritFPTAS.SCGreenSplice
import CritFPTAS.SCGenDart
import CritFPTAS.Walks
import CritFPTAS.WalksCycleC
import CritFPTAS.WalksPaths
import CritFPTAS.WalksModel
import CritFPTAS.WalksT4
import CritFPTAS.ScaleLocal

/-!
# CLOCKS-ROWS node `c12_approx` ([C12-CYC]; obligation `scclkrows`, round 1)

Node file (report `SCCLKROWS-design.md` §11.2). Frozen statement: `SCClkRowsNodes.lean` v1, line 408
(`N.c12_approx`, v1 form of review P6: `hf0` only under the degree bound); proved here as
`NP.c12_approx` with the signature copied verbatim from `frozen/scclkrows/plan/PlanSigs.lean`
(`may_assume = [c12_GT]`, taken as `(H_c12_GT : C12GTStmt d)`), with the alias `NP.c12_approx_proof`.

Source (clocks.md (C12): "Moreover `T` preserves approximation by cycles. The part of its series
with too many terms or some times too close to zero has `G T_tail ≤ ε G` by the same integrable
majorant. The rest has fixed finite range and bounded entries").

## Proof

Write `𝖳_n = e^δ X_n`, `X_n = ∏_{k<n} (I + M_k)`, `M_k = ε_n Q_{t_{k+1}}` (`t_{k+1} = (k+1)δ/n`).
* **Expansion without subsets** (`c12_approx_tr`): `F_n^K` is the sum of the ordered products with at
  most `K` steps, all at *good* times `t_{k+1} ≥ t₀`, defined by the recursion
  `F_{n+1}^{K+1} = F_n^{K+1} + F_n^K A_n`, `F^0 = F_0 = I` (`A_k = M_k` at good times, `0` otherwise).
* **Tail** (`c12_approx_tail`): if `M_k ≤ β M'_k` for every `k` and `M_k ≤ γ M'_k` at bad times, then
  `X_n − F_n^K ≤ (β^{K+1} + γ) X'_n` entrywise (induction on `n` for all `K` at once). With
  `M'_k = ε_n Q'_{t_{k+1}}`, `Q' = Q` at the exponent `α' = (α + 1/2)/2` and the constant `2C_q`,
  `Q_u ≤ (u^{α'−α}/2) Q'_u` for `0 < u ≤ 1` (`c12_approx_Qu_le`), so `β = 1/2`, `γ = t₀^{α'−α}`.
  The majorant is `e^δ X'_n = 𝖳'_n`, and `G𝖳'_n ≤ C' G` is `c12_GT` at `(α', δ, 2C_q)` — the "same
  integrable majorant" of the source.
* **Rest** (`c12_approx_tr_range`, `c12_approx_tr_row`): at good times `Q_u` has range
  `⌊u^{-α}⌋ ≤ L = ⌊t₀^{-α}⌋` and row sums `≤ ρ = C_q t₀^{-α}(L+1)(d+1)/d` (`Σ_y G_m(x,y) ≤ (d+1)/d`),
  so `F_n^K` has range `≤ KL` and row sums `≤ (1+ε_nρ)^n ≤ e^{δρ}`.
* **Assembly** (`c12_approx`): `f ≤ C₁ h + e₁` with `h = Σ_{dist ≤ R₁} D`, `‖e₁‖_G ≤ ε₁`; then
  `𝖳f ≤ C₁ e^δ F h + C₁ (𝖳 − e^δF)⁺ h + 𝖳 e₁`; the first term is `≤ C₁ e^δ e^{δρ} Σ_{dist ≤ KL+R₁} D`,
  the other two are the error `e`, with `‖𝖳e₁‖_G ≤ C_T ε₁` (`c12_GT` at `(α, δ, C_q)`) and
  `‖(𝖳 − e^δF)⁺ h‖_G ≤ 2θ C' ‖h‖_G ≤ 2θ C' C_B ‖D‖_G` (`potLe_ball` for `D`, `green_cycle_bound`).
  The constants `ε₁, θ, t₀, K, L, ρ` are fixed before the graph and `j` (P16 rule 1).

**Reused (exact names):** `CritFPTAS.green_cycle_bound` (walks.md (14), `‖D‖_G ≤ C`),
`Walks.green_square_sum`, `SCGreen.nbr_green_le`, `SCGen.sum_nbr_swap`, `Walks.greenFn_symm`,
`Walks.greenFn_nonneg`, `Walks.greenTail_nonneg`, `SCClock.gridT_hit` (`ε_n ≤ δ/n`),
`Walks.sum_path_eq_sum_live`, `Walks.sum_pl_to_live`, `Walks.sum_pl_symm`, `Walks.live_ne_nil`,
`Walks.mem_liveSet`, `Walks.liveWt`, `Walks.survLen`, `Walks.survLen_le_one`; the proofs of the
sibling nodes `NP.potLe_ball` (`scclkrowsN_potLe_ball.lean`) and `NP.c8_sum_greenLen_le`
(`scclkrowsN_c8.lean`), both sorry-free but not in the root, are **copied** here under the prefix
`c12_approx_` (a node file may not import another node file). Mathlib: `Matrix.mul_apply`,
`Matrix.one_apply`, `Real.rpow_le_rpow_of_exponent_ge`, `Real.rpow_le_rpow_of_nonpos`,
`Real.rpow_le_rpow`, `Real.rpow_inv_rpow`, `Real.rpow_add`, `Real.add_one_le_exp`,
`Real.exp_nat_mul`, `exists_pow_lt_of_lt_one`, `Nat.floor_le_floor`, `Finset.range_subset_range`.
AI work, not human-reviewed.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCClkRows
namespace NP

open Finset SimpleGraph

/-! ## Balls -/

section ball

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

theorem c12_approx_mem_ballG {x y : V} {r : ℕ} :
    y ∈ ballG G x r ↔ ∃ p : G.Walk x y, p.length ≤ r := by
  simp [ballG]

theorem c12_approx_ballG_self (x : V) (r : ℕ) : x ∈ ballG G x r :=
  c12_approx_mem_ballG.2 ⟨Walk.nil, by simp⟩

theorem c12_approx_ballG_mono {x y : V} {a b : ℕ} (hab : a ≤ b) (h : y ∈ ballG G x a) :
    y ∈ ballG G x b := by
  obtain ⟨p, hp⟩ := c12_approx_mem_ballG.1 h
  exact c12_approx_mem_ballG.2 ⟨p, hp.trans hab⟩

theorem c12_approx_ballG_trans {x y z : V} {a b : ℕ} (h1 : y ∈ ballG G x a)
    (h2 : z ∈ ballG G y b) : z ∈ ballG G x (a + b) := by
  obtain ⟨p, hp⟩ := c12_approx_mem_ballG.1 h1
  obtain ⟨q, hq⟩ := c12_approx_mem_ballG.1 h2
  exact c12_approx_mem_ballG.2 ⟨p.append q, by rw [Walk.length_append]; omega⟩

end ball

/-! ## Ordered products of nonnegative matrices -/

section mat

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The ordered product `∏_{k<n} (I + M_k)` (increasing `k`, as in `Tj`). -/
def c12_approx_prod (M : ℕ → Matrix V V ℝ) (n : ℕ) : Matrix V V ℝ :=
  ((List.range n).map (fun k => (1 : Matrix V V ℝ) + M k)).prod

theorem c12_approx_prod_zero (M : ℕ → Matrix V V ℝ) : c12_approx_prod M 0 = 1 := by
  simp [c12_approx_prod]

theorem c12_approx_prod_succ (M : ℕ → Matrix V V ℝ) (n : ℕ) :
    c12_approx_prod M (n + 1) = c12_approx_prod M n * (1 + M n) := by
  simp [c12_approx_prod, List.range_succ, List.prod_append]

/-- The truncated expansion: the ordered products of at most `K` factors `A_k`, `k < n`
(`F_0^K = F_n^0 = I`, `F_{n+1}^{K+1} = F_n^{K+1} + F_n^K A_n`). -/
def c12_approx_tr (A : ℕ → Matrix V V ℝ) : ℕ → ℕ → Matrix V V ℝ
  | 0, _ => 1
  | _ + 1, 0 => 1
  | n + 1, K + 1 => c12_approx_tr A n (K + 1) + c12_approx_tr A n K * A n

theorem c12_approx_tr_zero_right (A : ℕ → Matrix V V ℝ) (n : ℕ) : c12_approx_tr A n 0 = 1 := by
  cases n <;> rfl

theorem c12_approx_tr_succ_succ (A : ℕ → Matrix V V ℝ) (n K : ℕ) :
    c12_approx_tr A (n + 1) (K + 1) = c12_approx_tr A n (K + 1) + c12_approx_tr A n K * A n :=
  rfl

theorem c12_approx_one_nonneg (x y : V) : 0 ≤ (1 : Matrix V V ℝ) x y := by
  rw [Matrix.one_apply]; split_ifs <;> norm_num

theorem c12_approx_mul_nonneg {A B : Matrix V V ℝ} (hA : ∀ x y, 0 ≤ A x y)
    (hB : ∀ x y, 0 ≤ B x y) (x y : V) : 0 ≤ (A * B) x y := by
  rw [Matrix.mul_apply]; exact sum_nonneg fun z _ => mul_nonneg (hA x z) (hB z y)

/-- `A ≤ A'`, `B ≤ c B'` entrywise, `B ≥ 0`, `A' ≥ 0` give `AB ≤ c A'B'`. -/
theorem c12_approx_mul_le {A A' B B' : Matrix V V ℝ} {c : ℝ} (hA : ∀ x y, A x y ≤ A' x y)
    (hB : ∀ x y, B x y ≤ c * B' x y) (hB0 : ∀ x y, 0 ≤ B x y) (hA'0 : ∀ x y, 0 ≤ A' x y)
    (x y : V) : (A * B) x y ≤ c * (A' * B') x y := by
  rw [Matrix.mul_apply, Matrix.mul_apply, mul_sum]
  refine sum_le_sum fun z _ => ?_
  calc A x z * B z y ≤ A' x z * (c * B' z y) :=
        mul_le_mul (hA x z) (hB z y) (hB0 z y) (hA'0 x z)
    _ = c * (A' x z * B' z y) := by ring

theorem c12_approx_mul_one_add_apply (X M : Matrix V V ℝ) (x y : V) :
    (X * (1 + M)) x y = X x y + (X * M) x y := by
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_apply]

theorem c12_approx_one_add_nonneg {M : Matrix V V ℝ} (hM : ∀ x y, 0 ≤ M x y) (x y : V) :
    0 ≤ (1 + M) x y := by
  rw [Matrix.add_apply]; exact add_nonneg (c12_approx_one_nonneg x y) (hM x y)

theorem c12_approx_prod_nonneg {M : ℕ → Matrix V V ℝ} (hM : ∀ k x y, 0 ≤ M k x y) :
    ∀ n x y, 0 ≤ c12_approx_prod M n x y := by
  intro n
  induction n with
  | zero => intro x y; rw [c12_approx_prod_zero]; exact c12_approx_one_nonneg x y
  | succ n ih =>
    intro x y
    rw [c12_approx_prod_succ]
    exact c12_approx_mul_nonneg ih (c12_approx_one_add_nonneg (hM n)) x y

theorem c12_approx_prod_mono {N : ℕ} {M M' : ℕ → Matrix V V ℝ} (hM : ∀ k x y, 0 ≤ M k x y)
    (hM' : ∀ k x y, 0 ≤ M' k x y) (hle : ∀ k, k < N → ∀ x y, M k x y ≤ M' k x y) :
    ∀ n, n ≤ N → ∀ x y, c12_approx_prod M n x y ≤ c12_approx_prod M' n x y := by
  intro n
  induction n with
  | zero => intro _ x y; rw [c12_approx_prod_zero, c12_approx_prod_zero]
  | succ n ih =>
    intro hn x y
    rw [c12_approx_prod_succ, c12_approx_prod_succ]
    have h := c12_approx_mul_le (c := 1) (B' := 1 + M' n) (ih (by omega))
      (fun x y => by
        rw [Matrix.add_apply, Matrix.add_apply, one_mul]
        linarith [hle n (by omega) x y])
      (c12_approx_one_add_nonneg (hM n)) (c12_approx_prod_nonneg hM' n) x y
    linarith

theorem c12_approx_tr_nonneg {A : ℕ → Matrix V V ℝ} (hA0 : ∀ k x y, 0 ≤ A k x y) :
    ∀ n K x y, 0 ≤ c12_approx_tr A n K x y := by
  intro n
  induction n with
  | zero => intro K x y; exact c12_approx_one_nonneg x y
  | succ n ih =>
    intro K x y
    cases K with
    | zero => exact c12_approx_one_nonneg x y
    | succ K =>
      rw [c12_approx_tr_succ_succ, Matrix.add_apply]
      exact add_nonneg (ih (K + 1) x y) (c12_approx_mul_nonneg (ih K) (hA0 n) x y)

/-- **Tail of the expansion.** If `M_k ≤ β M'_k` (`β ≤ 1`) and at each step either `A_k = M_k`
(a good time) or `A_k = 0` and `M_k ≤ γ M'_k` (a bad time), then
`∏(I+M_k) − F_n^K ≤ (β^{K+1} + γ) ∏(I+M'_k)` entrywise: every omitted ordered product has more
than `K` factors or a bad factor. -/
theorem c12_approx_tail {N : ℕ} (M M' A : ℕ → Matrix V V ℝ) {β γ : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) (hγ : 0 ≤ γ) (hM0 : ∀ k x y, 0 ≤ M k x y) (hM'0 : ∀ k x y, 0 ≤ M' k x y)
    (hMβ : ∀ k, k < N → ∀ x y, M k x y ≤ β * M' k x y)
    (hA : ∀ k, k < N → A k = M k ∨ (A k = 0 ∧ ∀ x y, M k x y ≤ γ * M' k x y)) :
    ∀ n, n ≤ N → ∀ K x y, c12_approx_prod M n x y - c12_approx_tr A n K x y ≤
      (β ^ (K + 1) + γ) * c12_approx_prod M' n x y := by
  intro n
  induction n with
  | zero =>
    intro _ K x y
    rw [c12_approx_prod_zero, c12_approx_prod_zero]
    have h1 : c12_approx_tr A 0 K = 1 := rfl
    rw [h1, sub_self]
    exact mul_nonneg (by positivity) (c12_approx_one_nonneg x y)
  | succ n ih =>
    intro hn K x y
    have hnN : n < N := by omega
    have hP'0 := c12_approx_prod_nonneg hM'0 n
    have hX : ∀ x y, c12_approx_prod M n x y ≤ c12_approx_prod M' n x y :=
      c12_approx_prod_mono hM0 hM'0 (fun k hk x y => (hMβ k hk x y).trans
        (by nlinarith [hM'0 k x y])) n (by omega)
    have hPM'0 : 0 ≤ (c12_approx_prod M' n * M' n) x y :=
      c12_approx_mul_nonneg hP'0 (hM'0 n) x y
    rw [c12_approx_prod_succ, c12_approx_prod_succ, c12_approx_mul_one_add_apply,
      c12_approx_mul_one_add_apply]
    cases K with
    | zero =>
      have h0 := ih (by omega) 0 x y
      rw [c12_approx_tr_zero_right] at h0
      rw [c12_approx_tr_zero_right]
      have h2 : (c12_approx_prod M n * M n) x y ≤ β * (c12_approx_prod M' n * M' n) x y :=
        c12_approx_mul_le hX (hMβ n hnN) (hM0 n) hP'0 x y
      have h3 : 0 ≤ γ * (c12_approx_prod M' n * M' n) x y := mul_nonneg hγ hPM'0
      simp only [zero_add, pow_one] at h0 ⊢
      nlinarith
    | succ K =>
      rw [c12_approx_tr_succ_succ, Matrix.add_apply]
      have hK1 := ih (by omega) (K + 1) x y
      rcases hA n hnN with hgood | ⟨hbad, hγn⟩
      · rw [hgood]
        have h2 : (c12_approx_prod M n * M n) x y - (c12_approx_tr A n K * M n) x y ≤
            ((β ^ (K + 1) + γ) * β) * (c12_approx_prod M' n * M' n) x y := by
          simp only [Matrix.mul_apply]
          rw [← sum_sub_distrib, mul_sum]
          refine sum_le_sum fun z _ => ?_
          have hz := ih (by omega) K x z
          calc c12_approx_prod M n x z * M n z y - c12_approx_tr A n K x z * M n z y
              = (c12_approx_prod M n x z - c12_approx_tr A n K x z) * M n z y := by ring
            _ ≤ ((β ^ (K + 1) + γ) * c12_approx_prod M' n x z) * (β * M' n z y) :=
                mul_le_mul hz (hMβ n hnN z y) (hM0 n z y)
                  (mul_nonneg (by positivity) (hP'0 x z))
            _ = ((β ^ (K + 1) + γ) * β) * (c12_approx_prod M' n x z * M' n z y) := by ring
        have h3 : ((β ^ (K + 1) + γ) * β) * (c12_approx_prod M' n * M' n) x y ≤
            (β ^ (K + 1 + 1) + γ) * (c12_approx_prod M' n * M' n) x y := by
          refine mul_le_mul_of_nonneg_right ?_ hPM'0
          rw [pow_succ β (K + 1)]
          nlinarith [mul_nonneg hγ (sub_nonneg.2 hβ1)]
        nlinarith
      · rw [hbad, Matrix.mul_zero, Matrix.zero_apply, add_zero]
        have h2 : (c12_approx_prod M n * M n) x y ≤ γ * (c12_approx_prod M' n * M' n) x y :=
          c12_approx_mul_le hX hγn (hM0 n) hP'0 x y
        have h3 : 0 ≤ β ^ (K + 1 + 1) * (c12_approx_prod M' n * M' n) x y :=
          mul_nonneg (by positivity) hPM'0
        nlinarith

/-- **Range of the truncated expansion**: `K` factors of range `≤ L` have range `≤ KL`. -/
theorem c12_approx_tr_range (G : SimpleGraph V) {A : ℕ → Matrix V V ℝ} {L : ℕ}
    (hA : ∀ k x y, A k x y ≠ 0 → y ∈ ballG G x L) :
    ∀ n K x y, c12_approx_tr A n K x y ≠ 0 → y ∈ ballG G x (K * L) := by
  have hone : ∀ (x y : V) (r : ℕ), (1 : Matrix V V ℝ) x y ≠ 0 → y ∈ ballG G x r := by
    intro x y r h
    by_cases hxy : x = y
    · subst hxy; exact c12_approx_ballG_self x r
    · exact absurd (Matrix.one_apply_ne hxy) h
  intro n
  induction n with
  | zero => intro K x y h; exact hone x y _ h
  | succ n ih =>
    intro K x y h
    cases K with
    | zero => exact hone x y _ h
    | succ K =>
      rw [c12_approx_tr_succ_succ, Matrix.add_apply] at h
      by_cases h1 : c12_approx_tr A n (K + 1) x y = 0
      · rw [h1, zero_add, Matrix.mul_apply] at h
        obtain ⟨z, _, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
        have hz1 : c12_approx_tr A n K x z ≠ 0 := left_ne_zero_of_mul hz
        have hz2 : A n z y ≠ 0 := right_ne_zero_of_mul hz
        have := c12_approx_ballG_trans (ih K x z hz1) (hA n z y hz2)
        rwa [show (K + 1) * L = K * L + L by ring]
      · exact ih (K + 1) x y h1

/-- **Row sums of the truncated expansion**: `≤ (1+ρ)^n` if every `A_k` has row sums `≤ ρ`. -/
theorem c12_approx_tr_row {A : ℕ → Matrix V V ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hA0 : ∀ k x y, 0 ≤ A k x y) (hA : ∀ k x, ∑ y, A k x y ≤ ρ) :
    ∀ n K x, ∑ y, c12_approx_tr A n K x y ≤ (1 + ρ) ^ n := by
  have hone : ∀ (x : V) (n : ℕ), ∑ y, (1 : Matrix V V ℝ) x y ≤ (1 + ρ) ^ n := by
    intro x n
    simp only [Matrix.one_apply, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact one_le_pow₀ (by linarith)
  intro n
  induction n with
  | zero => intro K x; exact hone x 0
  | succ n ih =>
    intro K x
    cases K with
    | zero => exact hone x _
    | succ K =>
      rw [c12_approx_tr_succ_succ]
      simp only [Matrix.add_apply, Matrix.mul_apply]
      rw [sum_add_distrib, sum_comm]
      have h2 : ∑ z, ∑ y, c12_approx_tr A n K x z * A n z y ≤
          ∑ z, c12_approx_tr A n K x z * ρ := by
        refine sum_le_sum fun z _ => ?_
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hA n z) (c12_approx_tr_nonneg hA0 n K x z)
      have h3 : ∑ z, c12_approx_tr A n K x z * ρ ≤ (1 + ρ) ^ n * ρ := by
        rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (ih K x) hρ
      have h4 := ih (K + 1) x
      rw [pow_succ]
      nlinarith

/-- **The good part on a function constant on the range**: if `h(y) ≤ H(x)` for `y` within
distance `KL` of `x`, then `Σ_y F_n^K(x,y) h(y) ≤ (1+ρ)^n H(x)`. -/
theorem c12_approx_good (G : SimpleGraph V) {A : ℕ → Matrix V V ℝ} {L K : ℕ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hA0 : ∀ k x y, 0 ≤ A k x y) (hArow : ∀ k x, ∑ y, A k x y ≤ ρ)
    (hArange : ∀ k x y, A k x y ≠ 0 → y ∈ ballG G x L) (h H : V → ℝ) (hh0 : ∀ y, 0 ≤ h y)
    (hH : ∀ x y, y ∈ ballG G x (K * L) → h y ≤ H x) (n : ℕ) (x : V) :
    ∑ y, c12_approx_tr A n K x y * h y ≤ (1 + ρ) ^ n * H x := by
  have hH0 : 0 ≤ H x := (hh0 x).trans (hH x x (c12_approx_ballG_self x _))
  calc ∑ y, c12_approx_tr A n K x y * h y ≤ ∑ y, c12_approx_tr A n K x y * H x := by
        refine sum_le_sum fun y _ => ?_
        by_cases hy : c12_approx_tr A n K x y = 0
        · rw [hy, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (hH x y (c12_approx_tr_range G hArange n K x y hy))
            (c12_approx_tr_nonneg hA0 n K x y)
    _ = (∑ y, c12_approx_tr A n K x y) * H x := by rw [sum_mul]
    _ ≤ (1 + ρ) ^ n * H x :=
        mul_le_mul_of_nonneg_right (c12_approx_tr_row hρ hA0 hArow n K x) hH0

/-- Transfer of the potential norm through a nonnegative matrix with `G B ≤ c G`. -/
theorem c12_approx_pot_mat (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (B : Matrix V V ℝ)
    {c : ℝ} (hc : 0 ≤ c)
    (hB : ∀ x w, ∑ z, Walks.greenFn G d x z * B z w ≤ c * Walks.greenFn G d x w)
    (g : V → ℝ) (hg0 : ∀ w, 0 ≤ g w) {K : ℝ} (hg : PotLe G d g K) :
    PotLe G d (fun z => ∑ w, B z w * g w) (c * K) := by
  intro x
  calc ∑ z, Walks.greenFn G d x z * ∑ w, B z w * g w
      = ∑ w, (∑ z, Walks.greenFn G d x z * B z w) * g w := by
        simp_rw [mul_sum, sum_mul]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ w, (c * Walks.greenFn G d x w) * g w :=
        sum_le_sum fun w _ => mul_le_mul_of_nonneg_right (hB x w) (hg0 w)
    _ = c * ∑ w, Walks.greenFn G d x w * g w := by
        rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    _ ≤ c * K := mul_le_mul_of_nonneg_left (hg x) hc

end mat

/-! ## Row sums of `G_l` (copied from the sibling node `c8`, `NP.c8_sum_greenLen_le`) -/

section rowsum

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- `Σ_y G_l(x,y) ≤ (d+1)/d`: at most `(d+1) d^{l-1}` simple paths of length `l` start at `x`
(proof copied from `NP.c8_sum_greenLen_le`, `scclkrowsN_c8.lean`). -/
theorem c12_approx_sum_greenLen_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (l : ℕ)
    (x : V) : ∑ y, Walks.greenLen G d l x y ≤ ((d : ℝ) + 1) / d := by
  set f : ℕ → ℝ := fun n => if n = l then ((d : ℝ)⁻¹) ^ n else 0 with hf
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : ∀ y, Walks.greenLen G d l x y = ∑ c ∈ Walks.pl G x y, f (c.length - 1) := by
    intro y
    unfold Walks.greenLen
    rw [Finset.sum_filter]
    exact Walks.sum_path_eq_sum_live G f x y
  have h2 : ∑ y, ∑ c ∈ Walks.pl G x y, f (c.length - 1) =
      ∑ c ∈ Walks.liveSet G x, f (c.length - 1) := by
    rw [← Walks.sum_pl_to_live (G := G) (fun c => f (c.length - 1)) x]
    exact Finset.sum_congr rfl fun y _ => Walks.sum_pl_symm (G := G) (fun n => f (n - 1)) x y
  have h3 : ∀ c ∈ Walks.liveSet G x, f (c.length - 1) ≤
      ((d : ℝ) + 1) / d * (if c.length = l + 1 then Walks.liveWt d c else 0) := by
    intro c hc
    have hne := Walks.live_ne_nil ((Walks.mem_liveSet G).1 hc)
    have hpos : 1 ≤ c.length := List.length_pos_iff.2 hne
    by_cases hj : c.length = l + 1
    · have hlj : c.length - 1 = l := by omega
      rw [if_pos hj, hf]
      simp only
      rw [if_pos hlj, hlj]
      unfold Walks.liveWt
      rcases Nat.eq_zero_or_pos l with rfl | hlpos
      · rw [if_pos (by omega), pow_zero, mul_one, le_div_iff₀ hdpos, one_mul]
        linarith
      · rw [if_neg (by omega)]
        obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
        have hk : c.length - 2 = k := by omega
        rw [hk]
        refine le_of_eq ?_
        have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
        have hd0 : (d : ℝ) ≠ 0 := hdpos.ne'
        rw [pow_succ]
        field_simp
    · have hlj : ¬ c.length - 1 = l := by omega
      rw [if_neg hj, mul_zero, hf]
      simp only
      rw [if_neg hlj]
  calc ∑ y, Walks.greenLen G d l x y = ∑ c ∈ Walks.liveSet G x, f (c.length - 1) := by
        rw [← h2]; exact Finset.sum_congr rfl fun y _ => h1 y
    _ ≤ ∑ c ∈ Walks.liveSet G x,
          ((d : ℝ) + 1) / d * (if c.length = l + 1 then Walks.liveWt d c else 0) :=
        Finset.sum_le_sum h3
    _ = ((d : ℝ) + 1) / d * Walks.survLen G d x (l + 1) := by
        rw [← Finset.mul_sum, Walks.survLen, Finset.sum_filter]
    _ ≤ ((d : ℝ) + 1) / d * 1 :=
        mul_le_mul_of_nonneg_left (Walks.survLen_le_one hd hdeg x (l + 1)) (by positivity)
    _ = ((d : ℝ) + 1) / d := mul_one _

end rowsum

/-! ## The kernels `Q_u` -/

section qu

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

theorem c12_approx_greenLen_nonneg (m : ℕ) (x y : V) : 0 ≤ Walks.greenLen G d m x y :=
  sum_nonneg fun _ _ => pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _

theorem c12_approx_Qu_nonneg {α Cq u : ℝ} (hCq : 0 ≤ Cq) (hu : 0 ≤ u) (x y : V) :
    0 ≤ Qu G d α Cq u x y := by
  unfold Qu
  exact mul_nonneg (mul_nonneg hCq (Real.rpow_nonneg hu _))
    (sum_nonneg fun m _ => c12_approx_greenLen_nonneg G d m x y)

/-- `Q_u ≤ (u^{α'−α}/2) Q'_u` for `0 < u ≤ 1`, `α ≤ α'`, where `Q'` has exponent `α'` and
constant `2C_q`. -/
theorem c12_approx_Qu_le {α α' Cq u : ℝ} (hαα' : α ≤ α') (hCq : 0 ≤ Cq) (hu0 : 0 < u)
    (hu1 : u ≤ 1) (x y : V) :
    Qu G d α Cq u x y ≤ (u ^ (α' - α) / 2) * Qu G d α' (2 * Cq) u x y := by
  unfold Qu
  have hpow : u ^ (-α) ≤ u ^ (-α') := Real.rpow_le_rpow_of_exponent_ge hu0 hu1 (by linarith)
  have hS : ∑ m ∈ range (⌊u ^ (-α)⌋₊ + 1), Walks.greenLen G d m x y ≤
      ∑ m ∈ range (⌊u ^ (-α')⌋₊ + 1), Walks.greenLen G d m x y := by
    refine sum_le_sum_of_subset_of_nonneg (range_subset_range.2 ?_)
      (fun m _ _ => c12_approx_greenLen_nonneg G d m x y)
    have := Nat.floor_le_floor (R := ℝ) hpow
    omega
  have heq : u ^ (α' - α) / 2 * (2 * Cq * u ^ (-α') *
      ∑ m ∈ range (⌊u ^ (-α')⌋₊ + 1), Walks.greenLen G d m x y) =
      Cq * u ^ (-α) * ∑ m ∈ range (⌊u ^ (-α')⌋₊ + 1), Walks.greenLen G d m x y := by
    have : u ^ (-α) = u ^ (α' - α) * u ^ (-α') := by
      rw [← Real.rpow_add hu0]; congr 1; ring
    rw [this]; ring
  rw [heq]
  exact mul_le_mul_of_nonneg_left hS (mul_nonneg hCq (Real.rpow_nonneg hu0.le _))

theorem c12_approx_greenLen_eq_zero {m : ℕ} {x y : V} (hy : y ∉ ballG G x m) :
    Walks.greenLen G d m x y = 0 := by
  unfold Walks.greenLen
  refine sum_eq_zero fun p hp => absurd ?_ hy
  rw [mem_filter] at hp
  exact c12_approx_mem_ballG.2 ⟨p.1, hp.2.le⟩

/-- `Q_u` has range `⌊u^{-α}⌋`. -/
theorem c12_approx_Qu_range {α Cq u : ℝ} {L : ℕ} (hL : ⌊u ^ (-α)⌋₊ ≤ L) {x y : V}
    (hy : y ∉ ballG G x L) : Qu G d α Cq u x y = 0 := by
  unfold Qu
  rw [sum_eq_zero fun m hm => c12_approx_greenLen_eq_zero G d (fun h => hy
    (c12_approx_ballG_mono (by rw [mem_range] at hm; omega) h)), mul_zero]

/-- Row sums of `Q_u`. -/
theorem c12_approx_Qu_row (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {α Cq u : ℝ}
    (hCq : 0 ≤ Cq) (hu : 0 ≤ u) (x : V) :
    ∑ y, Qu G d α Cq u x y ≤
      Cq * u ^ (-α) * (((⌊u ^ (-α)⌋₊ + 1 : ℕ) : ℝ) * (((d : ℝ) + 1) / d)) := by
  unfold Qu
  rw [← mul_sum, sum_comm]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hCq (Real.rpow_nonneg hu _))
  calc ∑ m ∈ range (⌊u ^ (-α)⌋₊ + 1), ∑ y, Walks.greenLen G d m x y
      ≤ ∑ m ∈ range (⌊u ^ (-α)⌋₊ + 1), ((d : ℝ) + 1) / d :=
        sum_le_sum fun m _ => c12_approx_sum_greenLen_le G d hd hdeg m x
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

end qu

/-! ## The potential norm of fixed-radius ball sums (copied from the sibling node `potLe_ball`)

The proof of `NP.potLe_ball` (`scclkrowsN_potLe_ball.lean`, sorry-free, not in the root), copied
under the prefix `c12_approx_pb_`: `ballSum f (r+1) x ≤ f x + Σ_{z∼x} ballSum f r z` and the
neighbour comparison `SCGreen.nbr_green_le`. -/

section potball

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

theorem c12_approx_pb_mono {f g : V → ℝ} (hfg : ∀ y, f y ≤ g y) {K : ℝ} (hg : PotLe G d g K) :
    PotLe G d f K := fun x =>
  (Finset.sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (hfg y) (Walks.greenFn_nonneg G d x y)).trans (hg x)

theorem c12_approx_pb_add {f g : V → ℝ} {K K' : ℝ} (hf : PotLe G d f K) (hg : PotLe G d g K') :
    PotLe G d (fun y => f y + g y) (K + K') := fun x => by
  simp only [mul_add, Finset.sum_add_distrib]
  exact add_le_add (hf x) (hg x)

theorem c12_approx_pb_sum_biUnion_le {ι : Type*} [DecidableEq ι] (g : V → ℝ)
    (hg : ∀ v, 0 ≤ g v) (s : Finset ι) (t : ι → Finset V) :
    ∑ v ∈ s.biUnion t, g v ≤ ∑ i ∈ s, ∑ v ∈ t i, g v := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hu : ∑ v ∈ t a ∪ s.biUnion t, g v ≤ ∑ v ∈ t a, g v + ∑ v ∈ s.biUnion t, g v := by
      rw [← Finset.sum_union_inter]
      have : 0 ≤ ∑ v ∈ t a ∩ s.biUnion t, g v := Finset.sum_nonneg fun v _ => hg v
      linarith
    linarith

theorem c12_approx_pb_nbrSum_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {B : ℝ}
    (hB : ∀ x, ∑ y, Walks.greenFn G d x y ^ 2 ≤ B) (g : V → ℝ) (hg : ∀ v, 0 ≤ g v) (x : V) :
    ∑ v, Walks.greenFn G d x v * ∑ y ∈ G.neighborFinset v, g y ≤
      ((d : ℝ) + 1) * ((d : ℝ) + Real.sqrt B) * ∑ y, Walks.greenFn G d x y * g y := by
  have hswap : ∑ v, Walks.greenFn G d x v * ∑ y ∈ G.neighborFinset v, g y =
      ∑ y, g y * ∑ v ∈ G.neighborFinset y, Walks.greenFn G d x v := by
    simp_rw [Finset.mul_sum]
    rw [SCGen.sum_nbr_swap G (fun v y => Walks.greenFn G d x v * g y)]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun v _ => ?_
    ring
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  have hcmp : ∀ v ∈ G.neighborFinset y,
      Walks.greenFn G d x v ≤ ((d : ℝ) + Real.sqrt B) * Walks.greenFn G d x y := by
    intro v hv
    rw [SimpleGraph.mem_neighborFinset] at hv
    rw [Walks.greenFn_symm G d x v, Walks.greenFn_symm G d x y]
    exact SCGreen.nbr_green_le hd hB hv.symm x
  have hsum : ∑ v ∈ G.neighborFinset y, Walks.greenFn G d x v ≤
      (G.neighborFinset y).card * (((d : ℝ) + Real.sqrt B) * Walks.greenFn G d x y) := by
    have := Finset.sum_le_sum hcmp
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  have hcard : ((G.neighborFinset y).card : ℝ) ≤ (d : ℝ) + 1 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; exact_mod_cast hdeg y
  have hG0 : 0 ≤ Walks.greenFn G d x y := Walks.greenFn_nonneg G d x y
  have hc0 : 0 ≤ (d : ℝ) + Real.sqrt B := by positivity
  calc g y * ∑ v ∈ G.neighborFinset y, Walks.greenFn G d x v
      ≤ g y * ((G.neighborFinset y).card * (((d : ℝ) + Real.sqrt B) * Walks.greenFn G d x y)) :=
        mul_le_mul_of_nonneg_left hsum (hg y)
    _ ≤ g y * (((d : ℝ) + 1) * (((d : ℝ) + Real.sqrt B) * Walks.greenFn G d x y)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard (by positivity)) (hg y)
    _ = ((d : ℝ) + 1) * ((d : ℝ) + Real.sqrt B) * (Walks.greenFn G d x y * g y) := by ring

theorem c12_approx_pb_nbr (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {B : ℝ}
    (hB : ∀ x, ∑ y, Walks.greenFn G d x y ^ 2 ≤ B) (g : V → ℝ) (hg : ∀ v, 0 ≤ g v) {K : ℝ}
    (hK : PotLe G d g K) :
    PotLe G d (fun v => ∑ y ∈ G.neighborFinset v, g y)
      (((d : ℝ) + 1) * ((d : ℝ) + Real.sqrt B) * K) := fun x =>
  (c12_approx_pb_nbrSum_le hd hdeg hB g hg x).trans
    (mul_le_mul_of_nonneg_left (hK x) (by positivity))

theorem c12_approx_pb_zero_le (f : V → ℝ) (hf : ∀ y, 0 ≤ f y) (x : V) :
    ballSum G f 0 x ≤ f x := by
  unfold ballSum
  have hsub : ballG G x 0 ⊆ {x} := by
    intro y hy
    simp only [ballG, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    obtain ⟨p, hp⟩ := hy
    rw [Finset.mem_singleton]
    exact (SimpleGraph.Walk.eq_of_length_eq_zero (Nat.le_zero.1 hp)).symm
  calc ∑ y ∈ ballG G x 0, f y ≤ ∑ y ∈ ({x} : Finset V), f y :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => hf y
    _ = f x := Finset.sum_singleton _ _

theorem c12_approx_pb_succ_le (f : V → ℝ) (hf : ∀ y, 0 ≤ f y) (r : ℕ) (x : V) :
    ballSum G f (r + 1) x ≤ f x + ∑ z ∈ G.neighborFinset x, ballSum G f r z := by
  unfold ballSum
  have hsub : ballG G x (r + 1) ⊆
      insert x ((G.neighborFinset x).biUnion fun z => ballG G z r) := by
    intro y hy
    simp only [ballG, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    obtain ⟨p, hp⟩ := hy
    rw [Finset.mem_insert, Finset.mem_biUnion]
    cases p with
    | nil => exact Or.inl rfl
    | @cons _ z _ h q =>
      right
      refine ⟨z, (G.mem_neighborFinset x z).2 h, ?_⟩
      simp only [ballG, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨q, ?_⟩
      rw [SimpleGraph.Walk.length_cons] at hp
      omega
  have hins : ∀ s : Finset V,
      ∑ y ∈ insert x s, f y ≤ f x + ∑ y ∈ s, f y := by
    intro s
    by_cases hx : x ∈ s
    · rw [Finset.insert_eq_of_mem hx]
      linarith [hf x]
    · rw [Finset.sum_insert hx]
  calc ∑ y ∈ ballG G x (r + 1), f y
      ≤ ∑ y ∈ insert x ((G.neighborFinset x).biUnion fun z => ballG G z r), f y :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => hf y
    _ ≤ f x + ∑ y ∈ (G.neighborFinset x).biUnion (fun z => ballG G z r), f y := hins _
    _ ≤ f x + ∑ z ∈ G.neighborFinset x, ∑ y ∈ ballG G z r, f y := by
        have := c12_approx_pb_sum_biUnion_le f hf (G.neighborFinset x) (fun z => ballG G z r)
        linarith

end potball

/-- `‖Σ_{dist(·,y)≤r} f(y)‖_G ≤ C_r ‖f‖_G` on graphs of maximum degree `≤ d+1` (the statement of
the sibling node `potLe_ball`, proof copied). -/
theorem c12_approx_potLe_ball {d : ℕ} (hd : 2 ≤ d) (r : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ f : V → ℝ, (∀ y, 0 ≤ f y) → ∀ K : ℝ, PotLe G d f K →
        PotLe G d (ballSum G f r) (C * K) := by
  obtain ⟨B, hB⟩ := Walks.green_square_sum.{0} d hd
  have hA0 : 0 ≤ ((d : ℝ) + 1) * ((d : ℝ) + Real.sqrt B) := by positivity
  induction r with
  | zero =>
    refine ⟨1, zero_le_one, fun V _ _ G _ hdeg f hf K hK => ?_⟩
    rw [one_mul]
    exact c12_approx_pb_mono (fun x => c12_approx_pb_zero_le f hf x) hK
  | succ r ih =>
    obtain ⟨C, hC0, hC⟩ := ih
    refine ⟨1 + ((d : ℝ) + 1) * ((d : ℝ) + Real.sqrt B) * C, by positivity,
      fun V _ _ G _ hdeg f hf K hK => ?_⟩
    have h1 := hC V G hdeg f hf K hK
    have h2 := c12_approx_pb_nbr (by omega) hdeg (hB V G hdeg) (ballSum G f r)
      (fun y => Finset.sum_nonneg fun z _ => hf z) h1
    have h3 := c12_approx_pb_add hK h2
    have hK' : (1 + ((d : ℝ) + 1) * ((d : ℝ) + Real.sqrt B) * C) * K =
        K + ((d : ℝ) + 1) * ((d : ℝ) + Real.sqrt B) * (C * K) := by ring
    rw [hK']
    exact c12_approx_pb_mono (g := fun x => f x + ∑ z ∈ G.neighborFinset x, ballSum G f r z)
      (fun x => c12_approx_pb_succ_le f hf r x) h3

/-! ## Potential-norm algebra -/

section potalg

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

theorem c12_approx_pot_add {a b : V → ℝ} {c Ka Kb : ℝ} (hc : 0 ≤ c) (ha : PotLe G d a Ka)
    (hb : PotLe G d b Kb) : PotLe G d (fun x => a x + c * b x) (Ka + c * Kb) := by
  intro x
  have h : ∑ y, Walks.greenFn G d x y * (a y + c * b y) =
      ∑ y, Walks.greenFn G d x y * a y + c * ∑ y, Walks.greenFn G d x y * b y := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact sum_congr rfl fun y _ => by ring
  rw [h]
  exact add_le_add (ha x) (mul_le_mul_of_nonneg_left (hb x) hc)

theorem c12_approx_pot_le {a : V → ℝ} {K K' : ℝ} (ha : PotLe G d a K) (hK : K ≤ K') :
    PotLe G d a K' := fun x => (ha x).trans hK

end potalg

/-! ## `Tj` as an ordered product over `ℕ`

In the frozen definition `Tj` the binder `k` is elaborated at type `ℝ` (because of `(k : ℝ)`),
so the product runs over the list `List.range j` cast to `ℝ` (the list monad's coercion
`do let a ← List.range j; pure ↑a`). The values are the same; `c12_approx_Tj_eq` rewrites it as the
product over `k : ℕ`. -/

theorem c12_approx_Tj_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (α δ Cq : ℝ) (n : ℕ) :
    Tj G d α δ Cq n = Real.exp δ •
      c12_approx_prod (fun k : ℕ => epsJ δ n • Qu G d α Cq (((k : ℝ) + 1) * δ / n)) n := by
  unfold Tj c12_approx_prod
  congr 2
  simp only [bind, pure]
  rw [← List.map_eq_flatMap, List.map_map]
  rfl

/-! ## The core estimate on one graph -/

section core

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Core of [C12-CYC] on one graph, at one grid.** With `L = ⌊t₀^{-α}⌋` and
`ρ = C_q t₀^{-α}(L+1)(d+1)/d`: for every `h ≥ 0` and `H` with `h(y) ≤ H(x)` within distance `KL`,
`𝖳_n h ≤ e^δ e^{δρ} H + B h`, where the error matrix `B = (𝖳_n − e^δ F_n^K)⁺ ≥ 0` has
`G B ≤ 2θ C' G` (`C'` the `c12_GT` constant at `(α', δ, 2C_q)`). -/
theorem c12_approx_core {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {α α' δ Cq : ℝ} (hα0 : 0 < α) (hαα' : α ≤ α') (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hCq : 0 ≤ Cq)
    {n : ℕ} (hn : 0 < n) {θ t0 C' : ℝ} (K : ℕ) (hθ : 0 ≤ θ) (ht00 : 0 < t0)
    (hγθ : t0 ^ (α' - α) ≤ θ) (hKθ : (1 / 2 : ℝ) ^ (K + 1) ≤ θ)
    (hT' : ∀ x z, ∑ y, Walks.greenFn G d x y * Tj G d α' δ (2 * Cq) n y z ≤
      C' * Walks.greenFn G d x z)
    (h H : V → ℝ) (hh0 : ∀ y, 0 ≤ h y)
    (hH : ∀ x y, y ∈ ballG G x (K * ⌊t0 ^ (-α)⌋₊) → h y ≤ H x) :
    ∃ B : Matrix V V ℝ, (∀ x y, 0 ≤ B x y) ∧
      (∀ x w, ∑ z, Walks.greenFn G d x z * B z w ≤ (2 * θ * C') * Walks.greenFn G d x w) ∧
      ∀ x, ∑ y, Tj G d α δ Cq n x y * h y ≤
        Real.exp δ * Real.exp (δ * (Cq * t0 ^ (-α) *
          (((⌊t0 ^ (-α)⌋₊ + 1 : ℕ) : ℝ) * (((d : ℝ) + 1) / d)))) * H x +
          ∑ y, B x y * h y := by
  have hgrid := SCClock.gridT_hit (τ := δ) hδ0.le hn
  have hε0 : 0 ≤ epsJ δ n := hgrid.2.1
  have hεle : epsJ δ n ≤ δ / n := hgrid.2.2.1
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hu0 : ∀ k : ℕ, 0 < ((k : ℝ) + 1) * δ / n := fun k => by positivity
  have hu1 : ∀ k, k < n → ((k : ℝ) + 1) * δ / n ≤ 1 := by
    intro k hk
    rw [div_le_one hnR]
    have : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
    nlinarith
  have hρ0 : 0 ≤ Cq * t0 ^ (-α) * (((⌊t0 ^ (-α)⌋₊ + 1 : ℕ) : ℝ) * (((d : ℝ) + 1) / d)) :=
    mul_nonneg (mul_nonneg hCq (Real.rpow_nonneg ht00.le _)) (by positivity)
  -- the factors of the products
  obtain ⟨M, hM⟩ : ∃ M : ℕ → Matrix V V ℝ,
      ∀ k, M k = epsJ δ n • Qu G d α Cq (((k : ℝ) + 1) * δ / n) := ⟨_, fun k => rfl⟩
  obtain ⟨M', hM'⟩ : ∃ M' : ℕ → Matrix V V ℝ,
      ∀ k, M' k = epsJ δ n • Qu G d α' (2 * Cq) (((k : ℝ) + 1) * δ / n) := ⟨_, fun k => rfl⟩
  have hTj : ∀ x y, Tj G d α δ Cq n x y = Real.exp δ * c12_approx_prod M n x y := by
    intro x y
    have : M = fun k : ℕ => epsJ δ n • Qu G d α Cq (((k : ℝ) + 1) * δ / n) := funext hM
    rw [this, c12_approx_Tj_eq, Matrix.smul_apply, smul_eq_mul]
  have hTj' : ∀ x y, Tj G d α' δ (2 * Cq) n x y = Real.exp δ * c12_approx_prod M' n x y := by
    intro x y
    have : M' = fun k : ℕ => epsJ δ n • Qu G d α' (2 * Cq) (((k : ℝ) + 1) * δ / n) := funext hM'
    rw [this, c12_approx_Tj_eq, Matrix.smul_apply, smul_eq_mul]
  have hQ' : ∀ (k : ℕ) x y, 0 ≤ Qu G d α' (2 * Cq) (((k : ℝ) + 1) * δ / n) x y :=
    fun k x y => c12_approx_Qu_nonneg G d (by linarith) (hu0 k).le x y
  have hM0 : ∀ k x y, 0 ≤ M k x y := fun k x y => by
    rw [hM, Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg hε0 (c12_approx_Qu_nonneg G d hCq (hu0 k).le x y)
  have hM'0 : ∀ k x y, 0 ≤ M' k x y := fun k x y => by
    rw [hM', Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg hε0 (hQ' k x y)
  have hMβ : ∀ k, k < n → ∀ x y, M k x y ≤ (1 / 2) * M' k x y := by
    intro k hk x y
    rw [hM, hM', Matrix.smul_apply, smul_eq_mul, Matrix.smul_apply, smul_eq_mul]
    have h1 := c12_approx_Qu_le G d (α' := α') hαα' hCq (hu0 k) (hu1 k hk) x y
    have h2 : (((k : ℝ) + 1) * δ / n) ^ (α' - α) ≤ 1 :=
      Real.rpow_le_one (hu0 k).le (hu1 k hk) (sub_nonneg.2 hαα')
    have h4 := h1.trans (mul_le_mul_of_nonneg_right (by linarith : _ / 2 ≤ (1 / 2 : ℝ))
      (hQ' k x y))
    calc epsJ δ n * Qu G d α Cq (((k : ℝ) + 1) * δ / n) x y
        ≤ epsJ δ n * (1 / 2 * Qu G d α' (2 * Cq) (((k : ℝ) + 1) * δ / n) x y) :=
          mul_le_mul_of_nonneg_left h4 hε0
      _ = 1 / 2 * (epsJ δ n * Qu G d α' (2 * Cq) (((k : ℝ) + 1) * δ / n) x y) := by ring
  -- the good steps
  obtain ⟨A, hA⟩ : ∃ A : ℕ → Matrix V V ℝ,
      ∀ k, A k = if t0 ≤ ((k : ℝ) + 1) * δ / n then M k else 0 := ⟨_, fun k => rfl⟩
  have hAk : ∀ k, k < n → A k = M k ∨ (A k = 0 ∧ ∀ x y, M k x y ≤ θ * M' k x y) := by
    intro k hk
    by_cases hg : t0 ≤ ((k : ℝ) + 1) * δ / n
    · left; rw [hA, if_pos hg]
    · right
      refine ⟨by rw [hA, if_neg hg], fun x y => ?_⟩
      rw [hM, hM', Matrix.smul_apply, smul_eq_mul, Matrix.smul_apply, smul_eq_mul]
      have h1 := c12_approx_Qu_le G d (α' := α') hαα' hCq (hu0 k) (hu1 k hk) x y
      have h2 : (((k : ℝ) + 1) * δ / n) ^ (α' - α) ≤ θ :=
        (Real.rpow_le_rpow (hu0 k).le (not_le.1 hg).le (sub_nonneg.2 hαα')).trans hγθ
      have h2' : 0 ≤ (((k : ℝ) + 1) * δ / n) ^ (α' - α) := Real.rpow_nonneg (hu0 k).le _
      have h4 := h1.trans (mul_le_mul_of_nonneg_right (by linarith : _ / 2 ≤ θ) (hQ' k x y))
      calc epsJ δ n * Qu G d α Cq (((k : ℝ) + 1) * δ / n) x y
          ≤ epsJ δ n * (θ * Qu G d α' (2 * Cq) (((k : ℝ) + 1) * δ / n) x y) :=
            mul_le_mul_of_nonneg_left h4 hε0
        _ = θ * (epsJ δ n * Qu G d α' (2 * Cq) (((k : ℝ) + 1) * δ / n) x y) := by ring
  have hA0 : ∀ k x y, 0 ≤ A k x y := by
    intro k x y
    rw [hA]
    split_ifs
    · exact hM0 k x y
    · exact le_refl _
  have hArange : ∀ k x y, A k x y ≠ 0 → y ∈ ballG G x ⌊t0 ^ (-α)⌋₊ := by
    intro k x y hne
    by_contra hy
    apply hne
    rw [hA]
    split_ifs with hg
    · rw [hM, Matrix.smul_apply, smul_eq_mul, c12_approx_Qu_range G d (Cq := Cq)
        (Nat.floor_le_floor (Real.rpow_le_rpow_of_nonpos ht00 hg (neg_nonpos.2 hα0.le))) hy,
        mul_zero]
    · rfl
  have hArow : ∀ k x, ∑ y, A k x y ≤ epsJ δ n *
      (Cq * t0 ^ (-α) * (((⌊t0 ^ (-α)⌋₊ + 1 : ℕ) : ℝ) * (((d : ℝ) + 1) / d))) := by
    intro k x
    rw [hA]
    split_ifs with hg
    · simp only [hM, Matrix.smul_apply, smul_eq_mul]
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ hε0
      refine (c12_approx_Qu_row G d (by omega) hdeg hCq (hu0 k).le x).trans ?_
      have hp : (((k : ℝ) + 1) * δ / n) ^ (-α) ≤ t0 ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos ht00 hg (neg_nonpos.2 hα0.le)
      have hfl : (((⌊(((k : ℝ) + 1) * δ / n) ^ (-α)⌋₊ + 1 : ℕ)) : ℝ) ≤
          ((⌊t0 ^ (-α)⌋₊ + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_le_add_right (Nat.floor_le_floor hp) 1
      have hd' : (0 : ℝ) ≤ ((d : ℝ) + 1) / d := by positivity
      exact mul_le_mul (mul_le_mul_of_nonneg_left hp hCq) (mul_le_mul_of_nonneg_right hfl hd')
        (by positivity) (mul_nonneg hCq (Real.rpow_nonneg ht00.le _))
    · simp only [Matrix.zero_apply, sum_const_zero]
      exact mul_nonneg hε0 hρ0
  -- the tail and the error matrix
  have htail := c12_approx_tail M M' A (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hθ hM0
    hM'0 hMβ hAk n le_rfl K
  have hP'0 := c12_approx_prod_nonneg hM'0 n
  obtain ⟨B, hB⟩ : ∃ B : Matrix V V ℝ, ∀ x y,
      B x y = max (Real.exp δ * (c12_approx_prod M n x y - c12_approx_tr A n K x y)) 0 :=
    ⟨Matrix.of fun x y =>
      max (Real.exp δ * (c12_approx_prod M n x y - c12_approx_tr A n K x y)) 0,
      fun x y => rfl⟩
  have he := Real.exp_pos δ
  have hBle : ∀ x y, B x y ≤ 2 * θ * Tj G d α' δ (2 * Cq) n x y := by
    intro x y
    rw [hTj', hB]
    have h1 := htail x y
    have h2 : ((1 / 2 : ℝ) ^ (K + 1) + θ) * c12_approx_prod M' n x y ≤
        2 * θ * c12_approx_prod M' n x y :=
      mul_le_mul_of_nonneg_right (by linarith) (hP'0 x y)
    refine max_le ?_ ?_
    · calc Real.exp δ * (c12_approx_prod M n x y - c12_approx_tr A n K x y)
          ≤ Real.exp δ * (2 * θ * c12_approx_prod M' n x y) :=
            mul_le_mul_of_nonneg_left (h1.trans h2) he.le
        _ = 2 * θ * (Real.exp δ * c12_approx_prod M' n x y) := by ring
    · exact mul_nonneg (by positivity) (mul_nonneg he.le (hP'0 x y))
  refine ⟨B, fun x y => by rw [hB]; exact le_max_right _ _, ?_, ?_⟩
  · intro x w
    calc ∑ z, Walks.greenFn G d x z * B z w
        ≤ ∑ z, Walks.greenFn G d x z * (2 * θ * Tj G d α' δ (2 * Cq) n z w) :=
          sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hBle z w)
            (Walks.greenFn_nonneg G d x z)
      _ = 2 * θ * ∑ z, Walks.greenFn G d x z * Tj G d α' δ (2 * Cq) n z w := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      _ ≤ 2 * θ * (C' * Walks.greenFn G d x w) :=
          mul_le_mul_of_nonneg_left (hT' x w) (by positivity)
      _ = 2 * θ * C' * Walks.greenFn G d x w := by ring
  · intro x
    set ρ := Cq * t0 ^ (-α) * (((⌊t0 ^ (-α)⌋₊ + 1 : ℕ) : ℝ) * (((d : ℝ) + 1) / d)) with hρ
    have hgood := c12_approx_good G (L := ⌊t0 ^ (-α)⌋₊) (K := K) (ρ := epsJ δ n * ρ)
      (mul_nonneg hε0 hρ0) hA0 hArow hArange h H hh0 hH n x
    have hpow : (1 + epsJ δ n * ρ) ^ n ≤ Real.exp (δ * ρ) := by
      have hnε : (n : ℝ) * epsJ δ n ≤ δ := by
        rw [le_div_iff₀ hnR] at hεle; linarith
      calc (1 + epsJ δ n * ρ) ^ n ≤ Real.exp (epsJ δ n * ρ) ^ n :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (epsJ δ n * ρ)]) n
        _ = Real.exp (n * (epsJ δ n * ρ)) := (Real.exp_natCast_mul n _).symm
        _ ≤ Real.exp (δ * ρ) := Real.exp_le_exp.2 (by nlinarith)
    have hH0 : 0 ≤ H x := (hh0 x).trans (hH x x (c12_approx_ballG_self x _))
    have hsplit : ∀ y, Tj G d α δ Cq n x y * h y ≤
        Real.exp δ * (c12_approx_tr A n K x y * h y) + B x y * h y := by
      intro y
      rw [hTj]
      have h1 : Real.exp δ * c12_approx_prod M n x y ≤
          Real.exp δ * c12_approx_tr A n K x y + B x y := by
        rw [hB]
        have := le_max_left (Real.exp δ * (c12_approx_prod M n x y - c12_approx_tr A n K x y)) 0
        linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (hh0 y)
      linarith
    calc ∑ y, Tj G d α δ Cq n x y * h y
        ≤ ∑ y, (Real.exp δ * (c12_approx_tr A n K x y * h y) + B x y * h y) :=
          sum_le_sum fun y _ => hsplit y
      _ = Real.exp δ * ∑ y, c12_approx_tr A n K x y * h y + ∑ y, B x y * h y := by
          rw [sum_add_distrib, mul_sum]
      _ ≤ Real.exp δ * ((1 + epsJ δ n * ρ) ^ n * H x) + ∑ y, B x y * h y := by
          gcongr
      _ ≤ Real.exp δ * (Real.exp (δ * ρ) * H x) + ∑ y, B x y * h y := by
          gcongr
      _ = Real.exp δ * Real.exp (δ * ρ) * H x + ∑ y, B x y * h y := by ring

end core

/-! ## [C12-CYC] -/

set_option linter.unusedVariables false in
/-- **[C12-CYC]** (clocks.md (C12): "Moreover `T` preserves approximation by cycles. The part of its
series with too many terms or some times too close to zero has `G T_tail ≤ ε G` by the same
integrable majorant. The rest has fixed finite range and bounded entries"). Uniformly in `j`.
Signature verbatim from the frozen template (`SCClkRowsNodes.lean` v1 l. 408, `PlanSigs.lean`),
with the `may_assume` input `(H_c12_GT : C12GTStmt d)` appended. The frozen hypothesis `hf0`
(`f ≥ 0`) is not needed by the proof (only the upper bound of `ApproxCyc` and `𝖳 ≥ 0` are used);
it is kept for the verbatim signature, so the unused-variable linter is silenced here. -/
theorem c12_approx {d : ℕ} (hd : 2 ≤ d) {α δ Cq : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hCq : 0 ≤ Cq)
    (f : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Unit → V → ℝ)
    (hf0 : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ x : V, 0 ≤ f V G () x)
    (hf : ApproxCyc d f)
    (H_c12_GT : C12GTStmt d) :
    ApproxCyc d (fun V _ _ G _ (j : ℕ) x => ∑ y, Tj G d α δ Cq (j + 1) x y * f V G () y) := by
  intro ε hε
  -- the comparison exponent `α' ∈ (α, 1/2)`
  have hα'0 : 0 < (α + 1 / 2) / 2 := by linarith
  have hα'1 : (α + 1 / 2) / 2 < 1 / 2 := by linarith
  have hαα' : α < (α + 1 / 2) / 2 := by linarith
  have hgap : 0 < (α + 1 / 2) / 2 - α := by linarith
  -- constants, all before the graph
  obtain ⟨CT, hCT0, hT⟩ := H_c12_GT hα0 hα1 hδ0 hδ1 hCq
  obtain ⟨C', hC'0, hT'⟩ := H_c12_GT hα'0 hα'1 hδ0 hδ1 (by linarith : (0 : ℝ) ≤ 2 * Cq)
  obtain ⟨KD, hKD⟩ := green_cycle_bound hd
  have hε1 : 0 < ε / (2 * (CT + 1)) := by positivity
  obtain ⟨C1, R1, hC1⟩ := hf _ hε1
  obtain ⟨CB, hCB0, hCB⟩ := c12_approx_potLe_ball hd R1
  have hC1p0 : 0 ≤ max C1 0 := le_max_right _ _
  have hKDp0 : 0 ≤ max KD 0 := le_max_right _ _
  have hX0 : 0 ≤ max C1 0 * C' * CB * max KD 0 := by positivity
  have hθ : 0 < ε / (4 * (max C1 0 * C' * CB * max KD 0 + 1)) := by positivity
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hθ (by norm_num : (1 / 2 : ℝ) < 1)
  have hm0 : 0 ≤ min (ε / (4 * (max C1 0 * C' * CB * max KD 0 + 1))) 1 :=
    le_min hθ.le zero_le_one
  have ht00 : 0 < (min (ε / (4 * (max C1 0 * C' * CB * max KD 0 + 1))) 1) ^
      (((α + 1 / 2) / 2 - α)⁻¹) :=
    Real.rpow_pos_of_pos (lt_min hθ one_pos) _
  have hγθ : ((min (ε / (4 * (max C1 0 * C' * CB * max KD 0 + 1))) 1) ^
      (((α + 1 / 2) / 2 - α)⁻¹)) ^ ((α + 1 / 2) / 2 - α) ≤
        ε / (4 * (max C1 0 * C' * CB * max KD 0 + 1)) := by
    rw [Real.rpow_inv_rpow hm0 hgap.ne']
    exact min_le_left _ _
  have hKθ : (1 / 2 : ℝ) ^ (K + 1) ≤ ε / (4 * (max C1 0 * C' * CB * max KD 0 + 1)) :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ K)).trans hK.le
  set θ := ε / (4 * (max C1 0 * C' * CB * max KD 0 + 1)) with hθdef
  set t0 := (min θ 1) ^ (((α + 1 / 2) / 2 - α)⁻¹) with ht0def
  set L := ⌊t0 ^ (-α)⌋₊ with hLdef
  set ρ := Cq * t0 ^ (-α) * (((L + 1 : ℕ) : ℝ) * (((d : ℝ) + 1) / d)) with hρdef
  refine ⟨max C1 0 * (Real.exp δ * Real.exp (δ * ρ)), K * L + R1, ?_⟩
  intro V _ _ G _ hdeg j
  -- the graph
  obtain ⟨hT0, hTG⟩ := hT V G hdeg (j + 1) (Nat.succ_pos j)
  obtain ⟨_, hT'G⟩ := hT' V G hdeg (j + 1) (Nat.succ_pos j)
  obtain ⟨e1, he10, he1pot, he1le⟩ := hC1 V G hdeg ()
  have hD0 : ∀ v, 0 ≤ cycleSum G d v := fun v =>
    mul_nonneg (by norm_num) (sum_nonneg fun u _ =>
      mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Walks.greenTail_nonneg G d 2 u v))
  have hh0 : ∀ y, 0 ≤ ballSum G (cycleSum G d) R1 y := fun y => sum_nonneg fun w _ => hD0 w
  have hH : ∀ x y, y ∈ ballG G x (K * L) →
      ballSum G (cycleSum G d) R1 y ≤ ∑ w ∈ ballG G x (K * L + R1), cycleSum G d w := by
    intro x y hy
    exact sum_le_sum_of_subset_of_nonneg (fun w hw => c12_approx_ballG_trans hy hw)
      (fun w _ _ => hD0 w)
  obtain ⟨B, hB0, hBG, hTh⟩ := c12_approx_core G hd hdeg hα0 hαα'.le hδ0 hδ1 hCq
    (Nat.succ_pos j) K hθ.le ht00 hγθ hKθ hT'G (ballSum G (cycleSum G d) R1)
    (fun x => ∑ w ∈ ballG G x (K * L + R1), cycleSum G d w) hh0 hH
  have hDpot : PotLe G d (cycleSum G d) (max KD 0) := fun a =>
    (hKD V G hdeg a).trans (le_max_left _ _)
  have hhpot := hCB V G hdeg (cycleSum G d) hD0 (max KD 0) hDpot
  have hfle : ∀ y, f V G () y ≤ max C1 0 * ballSum G (cycleSum G d) R1 y + e1 y := by
    intro y
    have h1 := he1le y
    have h2 : C1 * ballSum G (cycleSum G d) R1 y ≤ max C1 0 * ballSum G (cycleSum G d) R1 y :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (hh0 y)
    unfold ballSum at h2 ⊢
    linarith
  refine ⟨fun x => ∑ y, Tj G d α δ Cq (j + 1) x y * e1 y +
    max C1 0 * ∑ y, B x y * ballSum G (cycleSum G d) R1 y, ?_, ?_, ?_⟩
  · intro x
    exact add_nonneg (sum_nonneg fun y _ => mul_nonneg (hT0 x y) (he10 y))
      (mul_nonneg hC1p0 (sum_nonneg fun y _ => mul_nonneg (hB0 x y) (hh0 y)))
  · have hp1 := c12_approx_pot_mat G d (Tj G d α δ Cq (j + 1)) hCT0 hTG e1 he10 he1pot
    have hp2 := c12_approx_pot_mat G d B (by positivity : 0 ≤ 2 * θ * C') hBG _ hh0 hhpot
    refine c12_approx_pot_le (c12_approx_pot_add hC1p0 hp1 hp2) ?_
    have ha : CT * (ε / (2 * (CT + 1))) ≤ ε / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hθ4 : 4 * θ * (max C1 0 * C' * CB * max KD 0) + 4 * θ = ε := by
      rw [hθdef]; field_simp
    have hb : max C1 0 * (2 * θ * C' * (CB * max KD 0)) ≤ ε / 2 := by
      have : max C1 0 * (2 * θ * C' * (CB * max KD 0)) =
          2 * θ * (max C1 0 * C' * CB * max KD 0) := by ring
      rw [this]
      nlinarith
    linarith
  · intro x
    show ∑ y, Tj G d α δ Cq (j + 1) x y * f V G () y ≤
      max C1 0 * (Real.exp δ * Real.exp (δ * ρ)) * ∑ y ∈ ballG G x (K * L + R1), cycleSum G d y +
        (∑ y, Tj G d α δ Cq (j + 1) x y * e1 y +
          max C1 0 * ∑ y, B x y * ballSum G (cycleSum G d) R1 y)
    have h1 : ∑ y, Tj G d α δ Cq (j + 1) x y * f V G () y ≤
        max C1 0 * ∑ y, Tj G d α δ Cq (j + 1) x y * ballSum G (cycleSum G d) R1 y +
          ∑ y, Tj G d α δ Cq (j + 1) x y * e1 y := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun y _ => ?_
      have := mul_le_mul_of_nonneg_left (hfle y) (hT0 x y)
      linarith
    have h2 := mul_le_mul_of_nonneg_left (hTh x) hC1p0
    calc ∑ y, Tj G d α δ Cq (j + 1) x y * f V G () y
        ≤ max C1 0 * ∑ y, Tj G d α δ Cq (j + 1) x y * ballSum G (cycleSum G d) R1 y +
          ∑ y, Tj G d α δ Cq (j + 1) x y * e1 y := h1
      _ ≤ max C1 0 * (Real.exp δ * Real.exp (δ * ρ) *
            ∑ w ∈ ballG G x (K * L + R1), cycleSum G d w +
            ∑ y, B x y * ballSum G (cycleSum G d) R1 y) +
          ∑ y, Tj G d α δ Cq (j + 1) x y * e1 y := by linarith
      _ = _ := by ring

/-- **[C12-CYC]** under the prover-task name (same type as `c12_approx`). -/
theorem c12_approx_proof {d : ℕ} (hd : 2 ≤ d) {α δ Cq : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hCq : 0 ≤ Cq)
    (f : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Unit → V → ℝ)
    (hf0 : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ x : V, 0 ≤ f V G () x)
    (hf : ApproxCyc d f)
    (H_c12_GT : C12GTStmt d) :
    ApproxCyc d (fun V _ _ G _ (j : ℕ) x => ∑ y, Tj G d α δ Cq (j + 1) x y * f V G () y) :=
  c12_approx hd hα0 hα1 hδ0 hδ1 hCq f hf0 hf H_c12_GT

/-- Consumer form: the node discharges the `may_assume` proposition `C12ApproxStmt d`
(`SCClkRowsDefsStmt.lean`, used by `tlim_approx`) from `C12GTStmt d`. -/
theorem c12_approx_asStmt {d : ℕ} (hd : 2 ≤ d) (H_c12_GT : C12GTStmt d) : C12ApproxStmt d :=
  fun hα0 hα1 hδ0 hδ1 hCq f hf0 hf => c12_approx hd hα0 hα1 hδ0 hδ1 hCq f hf0 hf H_c12_GT

end NP
end SCClkRows
end CritFPTAS

#print axioms CritFPTAS.SCClkRows.NP.c12_approx
#print axioms CritFPTAS.SCClkRows.NP.c12_approx_proof
#print axioms CritFPTAS.SCClkRows.NP.c12_approx_asStmt
