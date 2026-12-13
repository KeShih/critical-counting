import CriticalCounting.HardCore.Gram.CondExp
import CriticalCounting.Integration.Greedy
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The greedy record sequence and its empirical mean

Paper, §2, "Finite measures instead of a semidefinite program":

> "If `Φ` has dimension `D`, successively choose records to keep the squared norm of the centered
> partial sum small. At each step minimize its inner product with the next vector by conditional
> expectations, first fixing the path one slot at a time, then the conditionally independent
> seeds. Only the linear form is minimized; the squared length of a centered summand is at most
> `4D`. Thus `M` choices give mean error `O(√(D/M))`, even allowing additive one in each
> inner-product comparison with the unconditional mean. Indeed the squared norm of the sum
> increases by at most `4D + 2` per step. Taking `M = e^{O_A(S)}` sufficiently large and using
> inverse-polynomial accuracy in `M, D, n` throughout suffices: the partial sums have entries
> `O(M)` and only `O(n)` decisions are made per record. Retain each chosen record in the piece
> with mass `1/M`, dropping zeros outside it."

This file is deliverable (b).

## The algorithm

Records `Ω` with a probability law `w`, a vector `Φ : Ω → κ → ℝ` with entries in `[-1, 1]`
(`D = |κ|`), keys `key` and `n` decisions per record (`CondExp.lean`), and a vector oracle
`orc : List β → κ → ℝ` for the conditional means of `Φ` on cylinders (`OracleAccurate`).

* `approxSum Φ orc R A = Σ_{ω ∈ R} (Φ ω A − orc [] A)`: the centered partial sum of the chosen
  records `R`, centered at the oracle's unconditional mean `orc []` (the exact mean is unknown).
* `nextRec`: the method of conditional expectations (`mcePoint`) for the linear form
  `ω ↦ Σ_A approxSum Φ orc R A · Φ ω A`, with the oracle `L ↦ Σ_A approxSum Φ orc R A · orc L A`.
* `recSeq j`: the `j`-th chosen record (from `0`); `recPrefix j` the list of the first `j`.
* `empMeas r M ω = M⁻¹ · #{i < M | r i = ω}`: mass `1/M` per chosen record.

## Main results

* `recSeq_inner_le`: with `S_j = Σ_{i<j} (Φ(r_i) − m)` (`m` the true mean) and `j ≤ M`,
  `⟪S_j, Φ(r_j) − m⟫ ≤ innerErr D M n η = 2 M D η (n (2 + η) + 1)`: the oracle errors (`η` per
  entry, `n` decisions, entries of the partial sum `≤ j (2 + η)`, centering at `orc []`) add up to
  the paper's "additive one" once `η` is inverse-polynomial in `M, D, n`.
* `recSeq_spec` (**main theorem**): every chosen record has positive weight and, entrywise,
  `|M⁻¹ Σ_{i<M} Φ(r_i)_A − E_w Φ_A| ≤ gramErr D M n η = √((4D + 2 innerErr)/M)`; via
  `Integration.norm_mean_le_of_inner_le` (the "`4D + 2` per step" lemma).
* `sum_empMeas_mul`: `Σ_ω empMeas r M ω · g ω = M⁻¹ Σ_{i<M} g (r i)`.
* `innerErr_le_one`, `gramErr_le_of_innerErr_le_one`: with `η ≤ 1` and `2 M D (3n+1) η ≤ 1`
  the error is `√((4D + 2)/M)`.
* `exactOracle_accurate`: the exact conditional means are a `0`-accurate oracle (non-vacuity of
  `OracleAccurate`; without a cost model it says nothing about Appendix A's running time).

## Deviations

* Explicit constants instead of `O(·)`; the oracle accuracy `η` is a parameter (the paper takes
  it inverse-polynomial so that `innerErr ≤ 1`; then the bound is `√((4D + 2)/M)`).
* The centering uses the oracle's unconditional mean `orc []`; the paper's "comparison with the
  unconditional mean" is the same quantity.
* The record law `w` is a probability law on all records (the paper's piece is encoded in `Φ`,
  which is set to zero off the piece; see `Piece.lean`).
-/

noncomputable section

open Finset
open scoped InnerProductSpace

set_option linter.unusedSectionVars false

namespace CriticalCounting.Gram

variable {Ω β κ : Type*} [Fintype Ω] [DecidableEq β] [Fintype κ]

/-- **The oracle hypothesis** (Appendix A, as used in §2): `orc` is `η`-accurate, entrywise, for
the conditional mean of the vector `Φ` on the cylinder of every prefix of at most `n` decisions
that has positive weight. -/
def OracleAccurate (key : ℕ → Ω → β) (w : Ω → ℝ) (Φ : Ω → κ → ℝ) (n : ℕ)
    (orc : List β → κ → ℝ) (η : ℝ) : Prop :=
  ∀ L : List β, L.length ≤ n → 0 < wsum w (cyl key L) →
    ∀ A, |orc L A - cmean w (fun ω => Φ ω A) (cyl key L)| ≤ η

/-- The exact conditional means. Without a cost model this is a `0`-accurate oracle
(`exactOracle_accurate`); the content of Appendix A is that an accurate oracle is computable in
time `e^{O(S)}`, which is not formalized. -/
def exactOracle (key : ℕ → Ω → β) (w : Ω → ℝ) (Φ : Ω → κ → ℝ) (L : List β) (A : κ) : ℝ :=
  cmean w (fun ω => Φ ω A) (cyl key L)

lemma exactOracle_accurate (key : ℕ → Ω → β) (w : Ω → ℝ) (Φ : Ω → κ → ℝ) (n : ℕ) :
    OracleAccurate key w Φ n (exactOracle key w Φ) 0 := by
  intro L _ _ A
  simp [exactOracle]

/-- The centered partial sum of the chosen records, centered at the oracle's unconditional
mean. -/
def approxSum (Φ : Ω → κ → ℝ) (orc : List β → κ → ℝ) (R : List Ω) (A : κ) : ℝ :=
  (R.map fun ω => Φ ω A - orc [] A).sum

/-- The oracle for the linear form `ω ↦ ⟪approxSum R, Φ ω⟫`. -/
def formOracle (Φ : Ω → κ → ℝ) (orc : List β → κ → ℝ) (R : List Ω) (L : List β) : ℝ :=
  ∑ A, approxSum Φ orc R A * orc L A

/-- The per-entry oracle error bound of the linear form after `j` choices. -/
def innerErr (D M n : ℕ) (η : ℝ) : ℝ := 2 * M * D * η * (n * (2 + η) + 1)

/-- The entrywise error of the empirical mean after `M` choices. -/
def gramErr (D M n : ℕ) (η : ℝ) : ℝ := √((4 * D + 2 * innerErr D M n η) / M)

lemma gramErr_nonneg (D M n : ℕ) (η : ℝ) : 0 ≤ gramErr D M n η := Real.sqrt_nonneg _

/-- "Inverse-polynomial accuracy in `M, D, n`": if `η ≤ 1` and `2 M D (3n + 1) η ≤ 1`, the
accumulated inner-product error is at most the paper's "additive one". -/
lemma innerErr_le_one {D M n : ℕ} {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hη : 2 * M * D * (3 * n + 1) * η ≤ 1) : innerErr D M n η ≤ 1 := by
  unfold innerErr
  have h0 : (0 : ℝ) ≤ 2 * M * D * η := by positivity
  have h1 : (n : ℝ) * (2 + η) + 1 ≤ 3 * n + 1 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  calc 2 * (M : ℝ) * D * η * (n * (2 + η) + 1) ≤ 2 * M * D * η * (3 * n + 1) :=
        mul_le_mul_of_nonneg_left h1 h0
    _ = 2 * M * D * (3 * n + 1) * η := by ring
    _ ≤ 1 := hη

lemma gramErr_mono {D M n n' : ℕ} {η : ℝ} (hη : 0 ≤ η) (h : n ≤ n') :
    gramErr D M n η ≤ gramErr D M n' η := by
  unfold gramErr innerErr
  apply Real.sqrt_le_sqrt
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg M)
  have hn : (n : ℝ) ≤ n' := by exact_mod_cast h
  have h0 : 0 ≤ 2 * (M : ℝ) * D * η := by positivity
  have h1 : (n : ℝ) * (2 + η) ≤ n' * (2 + η) := mul_le_mul_of_nonneg_right hn (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left h1 h0]

/-- With the accumulated inner-product error at most one, the entrywise error is
`√((4D + 2)/M)`: the paper's `O(√(D/M))` ("the squared norm of the sum increases by at most
`4D + 2` per step"). -/
lemma gramErr_le_of_innerErr_le_one {D M n : ℕ} {η : ℝ} (h : innerErr D M n η ≤ 1) :
    gramErr D M n η ≤ √((4 * D + 2) / M) := by
  unfold gramErr
  apply Real.sqrt_le_sqrt
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg M)
  linarith

variable [Nonempty β] [Nonempty Ω]

/-- The next record: the method of conditional expectations for the linear form
`ω ↦ ⟪approxSum R, Φ ω⟫`. -/
def nextRec (key : ℕ → Ω → β) (n : ℕ) (w : Ω → ℝ) (Φ : Ω → κ → ℝ)
    (orc : List β → κ → ℝ) (R : List Ω) : Ω :=
  mcePoint key w (formOracle Φ orc R) n

/-- The list of the first `j` chosen records. -/
def recPrefix (key : ℕ → Ω → β) (n : ℕ) (w : Ω → ℝ) (Φ : Ω → κ → ℝ)
    (orc : List β → κ → ℝ) : ℕ → List Ω
  | 0 => []
  | j + 1 => recPrefix key n w Φ orc j ++ [nextRec key n w Φ orc (recPrefix key n w Φ orc j)]

/-- The `j`-th chosen record (indexed from `0`). -/
def recSeq (key : ℕ → Ω → β) (n : ℕ) (w : Ω → ℝ) (Φ : Ω → κ → ℝ)
    (orc : List β → κ → ℝ) (j : ℕ) : Ω :=
  nextRec key n w Φ orc (recPrefix key n w Φ orc j)

variable {key : ℕ → Ω → β} {n : ℕ} {w : Ω → ℝ} {Φ : Ω → κ → ℝ} {orc : List β → κ → ℝ}

lemma recPrefix_eq (j : ℕ) :
    recPrefix key n w Φ orc j = (List.range j).map (recSeq key n w Φ orc) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [recPrefix, List.range_succ, List.map_append, ← ih]
    rfl

lemma approxSum_recPrefix (j : ℕ) (A : κ) :
    approxSum Φ orc (recPrefix key n w Φ orc j) A
      = ∑ i ∈ range j, (Φ (recSeq key n w Φ orc i) A - orc [] A) := by
  rw [approxSum, recPrefix_eq, List.map_map]
  exact Integration.list_sum_map_range _ j

/-! ### Elementary bounds -/

lemma abs_mean_le (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (hΦ : ∀ ω A, |Φ ω A| ≤ 1)
    (A : κ) : |∑ ω, w ω * Φ ω A| ≤ 1 := by
  calc |∑ ω, w ω * Φ ω A| ≤ ∑ ω, |w ω * Φ ω A| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ω, w ω := Finset.sum_le_sum fun ω _ => by
        rw [abs_mul, abs_of_nonneg (hw0 ω)]
        exact mul_le_of_le_one_right (hw0 ω) (hΦ ω A)
    _ = 1 := hw1

lemma abs_orc_nil_sub_le (hw1 : ∑ ω, w ω = 1) {η : ℝ}
    (horc : OracleAccurate key w Φ n orc η) (A : κ) :
    |orc [] A - ∑ ω, w ω * Φ ω A| ≤ η := by
  have h := horc [] (by simp) (by rw [cyl_nil]; unfold wsum; rw [hw1]; exact one_pos) A
  rwa [cyl_nil, cmean_univ_of_sum_one hw1] at h

/-! ### One greedy step -/

/-- **The inner product of the centered partial sum with the next centered summand** is at most
`innerErr`: the paper's "additive one in each inner-product comparison". -/
theorem recSeq_inner_le (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (hΦ : ∀ ω A, |Φ ω A| ≤ 1)
    (hsep : ∀ ω ω', 0 < w ω → 0 < w ω' → (∀ i < n, key i ω = key i ω') → ω = ω')
    {η : ℝ} (hη : 0 ≤ η) (horc : OracleAccurate key w Φ n orc η) {M j : ℕ} (hj : j ≤ M) :
    0 < w (recSeq key n w Φ orc j) ∧
    ∑ A, (∑ i ∈ range j, (Φ (recSeq key n w Φ orc i) A - ∑ ω, w ω * Φ ω A))
        * (Φ (recSeq key n w Φ orc j) A - ∑ ω, w ω * Φ ω A)
      ≤ innerErr (Fintype.card κ) M n η := by
  set r := recSeq key n w Φ orc
  set m : κ → ℝ := fun A => ∑ ω, w ω * Φ ω A with hm
  set mh : κ → ℝ := fun A => orc [] A
  set Sh : κ → ℝ := fun A => approxSum Φ orc (recPrefix key n w Φ orc j) A with hSh
  have hSh' : ∀ A, Sh A = ∑ i ∈ range j, (Φ (r i) A - mh A) := fun A => approxSum_recPrefix j A
  have hmabs : ∀ A, |m A| ≤ 1 := abs_mean_le hw0 hw1 hΦ
  have hmh : ∀ A, |mh A - m A| ≤ η := abs_orc_nil_sub_le hw1 horc
  have hpos : 0 < ∑ ω, w ω := by rw [hw1]; exact one_pos
  -- bound on the entries of the approximate partial sum
  have hShabs : ∀ A, |Sh A| ≤ j * (2 + η) := by
    intro A
    rw [hSh']
    calc |∑ i ∈ range j, (Φ (r i) A - mh A)| ≤ ∑ i ∈ range j, |Φ (r i) A - mh A| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ range j, (2 + η) := Finset.sum_le_sum fun i _ => by
          have h1 := hΦ (r i) A
          have h2 := hmh A
          have h3 := hmabs A
          rw [abs_le] at h1 h2 h3 ⊢
          constructor <;> linarith
      _ = j * (2 + η) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- the method of conditional expectations for the linear form
  set f : Ω → ℝ := fun ω => ∑ A, Sh A * Φ ω A
  set ε : ℝ := (∑ A, |Sh A|) * η
  have hg : ∀ L : List β, L.length ≤ n → 0 < wsum w (cyl key L) →
      |formOracle Φ orc (recPrefix key n w Φ orc j) L - cmean w f (cyl key L)| ≤ ε := by
    intro L hL hLpos
    exact abs_linear_oracle_sub_le Sh (fun A ω => Φ ω A) (cyl key L) (orc L)
      (horc L hL hLpos)
  obtain ⟨hrpos, hrle⟩ := mcePoint_spec hw0 hpos hg hsep
  have hrj : mcePoint key w (formOracle Φ orc (recPrefix key n w Φ orc j)) n = r j := rfl
  rw [hrj] at hrpos hrle
  refine ⟨hrpos, ?_⟩
  have hcm : cmean w f univ = ∑ A, Sh A * m A := by
    rw [cmean_sum_mul Sh (fun A ω => Φ ω A), Finset.sum_congr rfl fun A _ => by
      rw [cmean_univ_of_sum_one hw1]]
  rw [hcm] at hrle
  -- the error of the linear-form oracle
  set D : ℝ := (Fintype.card κ : ℝ)
  have hε : ε ≤ D * (j * (2 + η)) * η := by
    have : ∑ A, |Sh A| ≤ D * (j * (2 + η)) := by
      calc ∑ A, |Sh A| ≤ ∑ _A : κ, (j * (2 + η)) := Finset.sum_le_sum fun A _ => hShabs A
        _ = D * (j * (2 + η)) := by simp [D]
    exact mul_le_mul_of_nonneg_right this hη
  -- the exact centered partial sum differs from `Sh` by `j (mh - m)`
  have hS : ∀ A, ∑ i ∈ range j, (Φ (r i) A - m A) = Sh A + j * (mh A - m A) := by
    intro A
    rw [hSh', ← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
    simp only [sub_sub_sub_cancel_left, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsplit : ∑ A, (∑ i ∈ range j, (Φ (r i) A - m A)) * (Φ (r j) A - m A)
      = (f (r j) - ∑ A, Sh A * m A) + ∑ A, j * (mh A - m A) * (Φ (r j) A - m A) := by
    simp only [hS, f, add_mul, Finset.sum_add_distrib, mul_sub, Finset.sum_sub_distrib]
    ring
  have hcross : ∑ A, j * (mh A - m A) * (Φ (r j) A - m A) ≤ D * (2 * j * η) := by
    calc ∑ A, (j : ℝ) * (mh A - m A) * (Φ (r j) A - m A)
        ≤ ∑ _A : κ, 2 * j * η := Finset.sum_le_sum fun A _ => by
          have h1 : |Φ (r j) A - m A| ≤ 2 := by
            have := hΦ (r j) A; have := hmabs A
            rw [abs_le] at *; constructor <;> linarith
          have h2 := hmh A
          have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
          calc (j : ℝ) * (mh A - m A) * (Φ (r j) A - m A)
              ≤ |(j : ℝ) * (mh A - m A) * (Φ (r j) A - m A)| := le_abs_self _
            _ = j * |mh A - m A| * |Φ (r j) A - m A| := by
                rw [abs_mul, abs_mul, abs_of_nonneg hj0]
            _ ≤ j * η * 2 := by
                apply mul_le_mul (mul_le_mul_of_nonneg_left h2 hj0) h1 (abs_nonneg _)
                exact mul_nonneg hj0 hη
            _ = 2 * j * η := by ring
      _ = D * (2 * j * η) := by simp [D]
  rw [hsplit]
  have hjM : (j : ℝ) ≤ M := by exact_mod_cast hj
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hfin : f (r j) - ∑ A, Sh A * m A ≤ 2 * n * (D * (j * (2 + η)) * η) := by
    have := mul_le_mul_of_nonneg_left hε (by positivity : (0 : ℝ) ≤ 2 * n)
    linarith
  unfold innerErr
  have hkey : 2 * (n : ℝ) * (D * (j * (2 + η)) * η) + D * (2 * j * η)
      = 2 * j * D * η * (n * (2 + η) + 1) := by ring
  have hmono : 2 * (j : ℝ) * D * η * (n * (2 + η) + 1) ≤ 2 * M * D * η * (n * (2 + η) + 1) := by
    have h0 : 0 ≤ D * η * (n * (2 + η) + 1) := by positivity
    nlinarith
  linarith

/-! ### The empirical mean -/

/-- The vectors of the paper as elements of the Euclidean space `ℝ^κ`. -/
abbrev vecE (x : κ → ℝ) : EuclideanSpace ℝ κ := WithLp.toLp 2 x

lemma inner_vecE (x y : κ → ℝ) : ⟪vecE x, vecE y⟫_ℝ = ∑ A, x A * y A := by
  rw [EuclideanSpace.inner_toLp_toLp]
  simp [dotProduct, mul_comm]

lemma norm_sq_vecE (x : κ → ℝ) : ‖vecE x‖ ^ 2 = ∑ A, x A ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]

/-- **Main theorem (deliverable (b)).** The greedy records have positive weight, and the empirical
mean of `Φ` over the first `M` of them matches the true mean entrywise within
`gramErr D M n η = √((4D + 2 innerErr D M n η)/M)`. -/
theorem recSeq_spec (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (hΦ : ∀ ω A, |Φ ω A| ≤ 1)
    (hsep : ∀ ω ω', 0 < w ω → 0 < w ω' → (∀ i < n, key i ω = key i ω') → ω = ω')
    {η : ℝ} (hη : 0 ≤ η) (horc : OracleAccurate key w Φ n orc η) {M : ℕ} (hM : 1 ≤ M) :
    (∀ j, 0 < w (recSeq key n w Φ orc j)) ∧
    ∀ A, |(M : ℝ)⁻¹ * ∑ i ∈ range M, Φ (recSeq key n w Φ orc i) A - ∑ ω, w ω * Φ ω A|
      ≤ gramErr (Fintype.card κ) M n η := by
  set r := recSeq key n w Φ orc
  set m : κ → ℝ := fun A => ∑ ω, w ω * Φ ω A
  refine ⟨fun j => (recSeq_inner_le hw0 hw1 hΦ hsep hη horc (M := j) le_rfl).1, ?_⟩
  intro A
  set D : ℝ := (Fintype.card κ : ℝ)
  set v : ℕ → κ → ℝ := fun i A => Φ (r i) A - m A
  set u : ℕ → EuclideanSpace ℝ κ := fun i => if i < M then vecE (v i) else 0
  have hmabs : ∀ A, |m A| ≤ 1 := abs_mean_le hw0 hw1 hΦ
  have hεin : 0 ≤ innerErr (Fintype.card κ) M n η := by unfold innerErr; positivity
  have hu : ∀ j, ‖u j‖ ^ 2 ≤ 4 * D := by
    intro j
    by_cases hj : j < M
    · simp only [u, if_pos hj]
      rw [norm_sq_vecE]
      calc ∑ A, v j A ^ 2 ≤ ∑ _A : κ, (4 : ℝ) := Finset.sum_le_sum fun A _ => by
            have h1 := hΦ (r j) A
            have h2 := hmabs A
            have : |v j A| ≤ 2 := by
              simp only [v]; rw [abs_le] at *; constructor <;> linarith
            nlinarith [abs_nonneg (v j A), sq_abs (v j A)]
        _ = 4 * D := by simp [D, mul_comm]
    · simp only [u, if_neg hj, norm_zero]
      norm_num
      exact Nat.cast_nonneg _
  have hin : ∀ j, ⟪∑ i ∈ range j, u i, u j⟫_ℝ ≤ innerErr (Fintype.card κ) M n η := by
    intro j
    by_cases hj : j < M
    · have hsum : ∑ i ∈ range j, u i = vecE (fun A => ∑ i ∈ range j, v i A) := by
        rw [Finset.sum_congr rfl fun i hi => (if_pos (by
          have := mem_range.mp hi; omega) : u i = vecE (v i))]
        rw [← WithLp.toLp_sum]
        congr 1
        funext A
        simp
      rw [hsum]
      simp only [u, if_pos hj]
      rw [inner_vecE]
      exact (recSeq_inner_le hw0 hw1 hΦ hsep hη horc hj.le).2
    · simp only [u, if_neg hj, inner_zero_right]
      exact hεin
  have hmean := Integration.norm_mean_le_of_inner_le u hu hin hM
  have hsumM : ∑ i ∈ range M, u i = vecE (fun A => ∑ i ∈ range M, v i A) := by
    rw [Finset.sum_congr rfl fun i hi => (if_pos (mem_range.mp hi) : u i = vecE (v i))]
    rw [← WithLp.toLp_sum]
    congr 1
    funext A
    simp
  rw [hsumM] at hmean
  have happ := PiLp.norm_apply_le ((M : ℝ)⁻¹ • vecE (fun A => ∑ i ∈ range M, v i A)) A
  have hval : ((M : ℝ)⁻¹ • vecE (fun A => ∑ i ∈ range M, v i A)) A
      = (M : ℝ)⁻¹ * ∑ i ∈ range M, Φ (r i) A - m A := by
    have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
    simp only [PiLp.smul_apply, smul_eq_mul, v, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  rw [hval, Real.norm_eq_abs] at happ
  exact happ.trans hmean

/-! ### The empirical measure -/

variable [DecidableEq Ω]

/-- The empirical measure of the first `M` records of a sequence: mass `1/M` per record. -/
def empMeas (r : ℕ → Ω) (M : ℕ) (ω : Ω) : ℝ :=
  (M : ℝ)⁻¹ * ((range M).filter fun i => r i = ω).card

lemma empMeas_nonneg (r : ℕ → Ω) (M : ℕ) (ω : Ω) : 0 ≤ empMeas r M ω := by
  unfold empMeas; positivity

lemma sum_empMeas_mul (r : ℕ → Ω) (M : ℕ) (g : Ω → ℝ) :
    ∑ ω, empMeas r M ω * g ω = (M : ℝ)⁻¹ * ∑ i ∈ range M, g (r i) := by
  unfold empMeas
  have h : ∀ ω, (((range M).filter fun i => r i = ω).card : ℝ) * g ω
      = ∑ i ∈ range M, if r i = ω then g ω else 0 := by
    intro ω
    rw [Finset.card_filter]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  simp_rw [mul_assoc, h, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_ite_eq]
  simp

end CriticalCounting.Gram
