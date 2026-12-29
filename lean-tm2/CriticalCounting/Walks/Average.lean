import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.List.FinRange
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Floor

/-!
# Walks/Average: one averaging rule (Lemma 1.1)

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §1.

> **Lemma 1.1.** Given a finite mixture of vectors of norm at most one in a Hilbert space, one can
> approximate its mean to error `M^{-1/2}` by the uniform average of `M` of the vectors, allowing
> repetitions. Only their Gram matrix and the mixture weights are needed.
>
> *Proof.* Subtract the mean from each vector. Starting at zero, repeatedly add the centered
> vector that minimizes the new squared norm. A draw from the mixture would increase it by at most
> one in expectation, since the cross term averages to zero. After `M` steps divide the sum by `M`.
> The comparisons use only inner products.

## The algorithm (`herd`)

Candidates are indexed by `Fin s`, with rational weights `w` and rational Gram matrix `K`.
The centered Gram matrix is `cgram w K i j = K i j − ∑_l w_l K_il − ∑_l w_l K_lj +
∑_{l,l'} w_l w_l' K_ll'` (`= ⟪v_i − v̄, v_j − v̄⟫`).  The greedy keeps the *score* of every
candidate, `score_j = ‖x + u_j‖² − ‖x‖² = 2⟪x, u_j⟫ + ‖u_j‖²` (`u_j = v_j − v̄`, `x` the current
centered sum), initially `cgram j j`; it picks the least index minimizing the score and updates
`score_j += 2 cgram i j`.  `herd M w K` is the list of the `M` chosen indices (empty if `s = 0`).
All of this is computable rational arithmetic.

## Main results

* `herd_length`: `(herd M w K).length = M` when `s > 0`.
* `norm_herd_sub_le` (**Lemma 1.1**): for a real inner product space `E`, `‖v i‖ ≤ 1`, `w ≥ 0`,
  `∑ w = 1`, `(K i j : ℝ) = ⟪v i, v j⟫` and `M ≥ 1`:
  `‖(M:ℝ)⁻¹ • ((herd M w K).map v).sum − ∑ i, (w i : ℝ) • v i‖ ≤ 1 / √M`.

## The rounding variant (remark after Lemma 1.1)

> If there are `s ≤ √M` candidates, one can instead round the masses to multiples of `1/M` by
> rounding down and then rounding up the largest remainders until the sum is one. Each mass
> changes by at most `1/M`, so the error is at most `s/M ≤ 1/√M`. Store multiplicities in binary.

* `roundMult M w i = ⌊M w_i⌋ + [i ∈ roundUp M w]`, where `roundUp` takes the first
  `M − ∑ ⌊M w_i⌋` indices in the order of decreasing remainder `M w_i − ⌊M w_i⌋` (computable).
* `sum_roundMult`: `∑ k_i = M`; `abs_roundMult_sub_le`: `|k_i − M w_i| ≤ 1`;
  `norm_round_sub_le`: `‖∑ (k_i/M) v_i − ∑ w_i v_i‖ ≤ s/M` (`M ≥ 1`, `‖v_i‖ ≤ 1`, `w ≥ 0`);
  `norm_round_sub_le_sqrt`: `≤ 1/√M` when `s ≤ √M`.

## Deviations

* Indices of the chosen vectors are returned as a list in the order of choice; the uniform average
  is `M⁻¹ •` the list sum.
* The table of §2.1 (`Walks/Ising/Table.lean`) uses the greedy only.  The rounding variant returns
  the multiplicities `k_i : ℕ` (the "binary storage" is the representation of `ℕ`); its error bound
  does not use the Gram matrix (and holds for any choice of `M − ∑⌊M w_i⌋` distinct indices to
  round up; the largest remainders are taken as in the paper).
-/

open Finset
open scoped RealInnerProductSpace

namespace CriticalCounting.Walks

variable {s : ℕ}

/-- The centered Gram matrix `⟪v_i − v̄, v_j − v̄⟫` expressed through `K` and `w`. -/
def cgram (w : Fin s → ℚ) (K : Fin s → Fin s → ℚ) (i j : Fin s) : ℚ :=
  K i j - ∑ l, w l * K i l - ∑ l, w l * K l j + ∑ l, ∑ l', w l * w l' * K l l'

/-- A left fold keeping the first minimizer of `f` (strict comparison: ties keep the earlier
index). -/
def argminFrom (f : Fin s → ℚ) (i₀ : Fin s) : Fin s :=
  (List.finRange s).foldl (fun best i => if f i < f best then i else best) i₀

theorem foldl_argmin_spec (f : Fin s → ℚ) (L : List (Fin s)) (init : Fin s) :
    f (L.foldl (fun best i => if f i < f best then i else best) init) ≤ f init ∧
      ∀ x ∈ L, f (L.foldl (fun best i => if f i < f best then i else best) init) ≤ f x := by
  induction L generalizing init with
  | nil => simp
  | cons a L ih =>
    rw [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (if f a < f init then a else init)
    have hb1 : f (if f a < f init then a else init) ≤ f init := by
      split_ifs with h
      · exact h.le
      · exact le_rfl
    have hb2 : f (if f a < f init then a else init) ≤ f a := by
      split_ifs with h
      · exact le_rfl
      · exact not_lt.1 h
    refine ⟨h1.trans hb1, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h1.trans hb2
    · exact h2 x hx

theorem argminFrom_le (f : Fin s → ℚ) (i₀ x : Fin s) : f (argminFrom f i₀) ≤ f x :=
  (foldl_argmin_spec f _ i₀).2 x (List.mem_finRange x)

/-- The greedy loop: `k` more choices from the score vector `sc`. -/
def herdAux (G : Fin s → Fin s → ℚ) (i₀ : Fin s) : ℕ → (Fin s → ℚ) → List (Fin s)
  | 0, _ => []
  | k + 1, sc =>
    let i := argminFrom sc i₀
    i :: herdAux G i₀ k (fun j => sc j + 2 * G i j)

/-- **The greedy of Lemma 1.1.** `M` indices chosen greedily from the weights `w` and the Gram
matrix `K` (empty if there are no candidates). -/
def herd (M : ℕ) (w : Fin s → ℚ) (K : Fin s → Fin s → ℚ) : List (Fin s) :=
  if h : 0 < s then herdAux (cgram w K) ⟨0, h⟩ M (fun j => cgram w K j j) else []

theorem herdAux_length (G : Fin s → Fin s → ℚ) (i₀ : Fin s) (k : ℕ) (sc : Fin s → ℚ) :
    (herdAux G i₀ k sc).length = k := by
  induction k generalizing sc with
  | zero => rfl
  | succ k ih => simp [herdAux, ih]

theorem herd_length (M : ℕ) (w : Fin s → ℚ) (K : Fin s → Fin s → ℚ) (hs : 0 < s) :
    (herd M w K).length = M := by
  simp [herd, hs, herdAux_length]

theorem herd_length_le (M : ℕ) (w : Fin s → ℚ) (K : Fin s → Fin s → ℚ) :
    (herd M w K).length ≤ M := by
  unfold herd
  split_ifs
  · rw [herdAux_length]
  · simp

/-! ### The analysis -/

section Analysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The cast of the centered Gram matrix is the Gram matrix of the centered vectors. -/
theorem cast_cgram (w : Fin s → ℚ) (K : Fin s → Fin s → ℚ) (v : Fin s → E)
    (hK : ∀ i j, (K i j : ℝ) = ⟪v i, v j⟫) (i j : Fin s) :
    (cgram w K i j : ℝ) =
      ⟪v i - ∑ l, (w l : ℝ) • v l, v j - ∑ l, (w l : ℝ) • v l⟫ := by
  set m := ∑ l, (w l : ℝ) • v l with hm
  have h1 : ∀ i, ⟪v i, m⟫ = ∑ l, (w l : ℝ) * (K i l : ℝ) := by
    intro i; simp only [m, inner_sum, real_inner_smul_right, hK]
  have h2 : ∀ j, ⟪m, v j⟫ = ∑ l, (w l : ℝ) * (K l j : ℝ) := by
    intro j; simp only [m, sum_inner, real_inner_smul_left, hK]
  have h3 : ⟪m, m⟫ = ∑ l, ∑ l', (w l : ℝ) * (w l' : ℝ) * (K l l' : ℝ) := by
    conv_lhs => rw [hm, sum_inner]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [real_inner_smul_left, ← hm, h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l' _ => ?_
    ring
  rw [inner_sub_left, inner_sub_right, inner_sub_right, h1, h2, h3, ← hK]
  simp only [cgram]
  push_cast
  ring

/-- The weighted second moment of the centered vectors is at most one. -/
theorem sum_weight_norm_sq_centered_le (w : Fin s → ℚ) (v : Fin s → E)
    (hv : ∀ i, ‖v i‖ ≤ 1) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    ∑ i, (w i : ℝ) * ‖v i - ∑ l, (w l : ℝ) • v l‖ ^ 2 ≤ 1 := by
  set m := ∑ l, (w l : ℝ) • v l with hm
  have hw1' : ∑ i, (w i : ℝ) = 1 := by exact_mod_cast hw1
  have hw0' : ∀ i, (0 : ℝ) ≤ w i := fun i => by exact_mod_cast hw0 i
  have hcross : ∑ i, (w i : ℝ) * ⟪v i, m⟫ = ⟪m, m⟫ := by
    simp only [m, sum_inner, real_inner_smul_left]
  have e : ∑ i, (w i : ℝ) * ‖v i - m‖ ^ 2 =
      ∑ i, (w i : ℝ) * ‖v i‖ ^ 2 - ‖m‖ ^ 2 := by
    have : ∀ i, (w i : ℝ) * ‖v i - m‖ ^ 2 =
        (w i : ℝ) * ‖v i‖ ^ 2 - 2 * ((w i : ℝ) * ⟪v i, m⟫) + (w i : ℝ) * ‖m‖ ^ 2 := by
      intro i; rw [norm_sub_sq_real]; ring
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hcross, ← Finset.sum_mul, hw1', real_inner_self_eq_norm_sq]
    ring
  rw [e]
  have h2 : ∑ i, (w i : ℝ) * ‖v i‖ ^ 2 ≤ ∑ i, (w i : ℝ) * 1 := by
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw0' i)
    have := hv i
    have h0 := norm_nonneg (v i)
    nlinarith
  simp only [mul_one] at h2
  rw [hw1'] at h2
  nlinarith [sq_nonneg ‖m‖]

/-- The invariant of the greedy loop: if the scores are `2⟪x, u_j⟫ + ‖u_j‖²`, then `k` more
greedy steps keep `‖x + ∑ chosen u‖² ≤ ‖x‖² + k`. -/
theorem herdAux_norm_sq_le (w : Fin s → ℚ) (K : Fin s → Fin s → ℚ) (v : Fin s → E)
    (hv : ∀ i, ‖v i‖ ≤ 1) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hK : ∀ i j, (K i j : ℝ) = ⟪v i, v j⟫) (i₀ : Fin s) (k : ℕ) :
    ∀ (sc : Fin s → ℚ) (x : E),
      (∀ j, (sc j : ℝ) = 2 * ⟪x, v j - ∑ l, (w l : ℝ) • v l⟫ +
        ‖v j - ∑ l, (w l : ℝ) • v l‖ ^ 2) →
      ‖x + ((herdAux (cgram w K) i₀ k sc).map fun j => v j - ∑ l, (w l : ℝ) • v l).sum‖ ^ 2 ≤
        ‖x‖ ^ 2 + k := by
  set m := ∑ l, (w l : ℝ) • v l with hm
  set u : Fin s → E := fun j => v j - m with hu
  have hw1' : ∑ i, (w i : ℝ) = 1 := by exact_mod_cast hw1
  have hw0' : ∀ i, (0 : ℝ) ≤ w i := fun i => by exact_mod_cast hw0 i
  have hmean : ∑ j, (w j : ℝ) • u j = 0 := by
    simp only [u, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1', one_smul, m,
      sub_self]
  have hvar := sum_weight_norm_sq_centered_le w v hv hw0 hw1
  induction k with
  | zero => intro sc x _; simp [herdAux]
  | succ k ih =>
    intro sc x hsc
    simp only [herdAux, List.map_cons, List.sum_cons]
    set i := argminFrom sc i₀
    -- the new scores
    have hsc' : ∀ j, ((sc j + 2 * cgram w K i j : ℚ) : ℝ) =
        2 * ⟪x + u i, u j⟫ + ‖u j‖ ^ 2 := by
      intro j
      rw [Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, cast_cgram w K v hK, hsc j, inner_add_left]
      ring
    have h1 := ih (fun j => sc j + 2 * cgram w K i j) (x + u i) hsc'
    rw [← add_assoc]
    refine h1.trans ?_
    -- `‖x + u_i‖² = ‖x‖² + score_i ≤ ‖x‖² + 1`
    have hstep : ‖x + u i‖ ^ 2 = ‖x‖ ^ 2 + (sc i : ℝ) := by
      rw [hsc i, norm_add_sq_real]
      simp only [u]
      ring
    have hmin : (sc i : ℝ) ≤ 1 := by
      have hle : ∀ j, (sc i : ℝ) ≤ sc j := fun j => by
        exact_mod_cast argminFrom_le sc i₀ j
      calc (sc i : ℝ) = ∑ j, (w j : ℝ) * sc i := by rw [← Finset.sum_mul, hw1', one_mul]
        _ ≤ ∑ j, (w j : ℝ) * sc j :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hle j) (hw0' j)
        _ = 2 * ⟪x, ∑ j, (w j : ℝ) • u j⟫ + ∑ j, (w j : ℝ) * ‖u j‖ ^ 2 := by
            rw [inner_sum]
            simp only [hsc, real_inner_smul_right, mul_add, Finset.sum_add_distrib,
              Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            ring
        _ ≤ 1 := by rw [hmean, inner_zero_right]; simpa using hvar
    rw [hstep]
    push_cast
    linarith

/-- **Lemma 1.1.** The greedy average of `M ≥ 1` chosen vectors approximates the mixture mean
to error `1/√M`, using only the weights and the Gram matrix. -/
theorem norm_herd_sub_le (M : ℕ) (hM : 1 ≤ M) (w : Fin s → ℚ) (K : Fin s → Fin s → ℚ)
    (v : Fin s → E) (hv : ∀ i, ‖v i‖ ≤ 1) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hK : ∀ i j, (K i j : ℝ) = ⟪v i, v j⟫) :
    ‖(M : ℝ)⁻¹ • ((herd M w K).map v).sum - ∑ i, (w i : ℝ) • v i‖ ≤ 1 / √(M : ℝ) := by
  have hs : 0 < s := by
    rcases Nat.eq_zero_or_pos s with rfl | h
    · simp at hw1
    · exact h
  set m := ∑ l, (w l : ℝ) • v l with hm
  set L := herd M w K with hL
  have hlen : L.length = M := herd_length M w K hs
  have hsc : ∀ j, ((cgram w K j j : ℚ) : ℝ) = 2 * ⟪(0 : E), v j - m⟫ + ‖v j - m‖ ^ 2 := by
    intro j
    rw [cast_cgram w K v hK, inner_zero_left, real_inner_self_eq_norm_sq]
    ring
  have hbound := herdAux_norm_sq_le w K v hv hw0 hw1 hK ⟨0, hs⟩ M _ 0 hsc
  simp only [zero_add, norm_zero] at hbound
  have hLdef : herdAux (cgram w K) ⟨0, hs⟩ M (fun j => cgram w K j j) = L := by
    simp [hL, herd, hs]
  rw [hLdef] at hbound
  -- `∑_{i∈L} (v i − m) = ∑_{i∈L} v i − M • m`
  have hsum : (L.map fun j => v j - m).sum = (L.map v).sum - (M : ℝ) • m := by
    have : ∀ L' : List (Fin s), (L'.map fun j => v j - m).sum =
        (L'.map v).sum - (L'.length : ℝ) • m := by
      intro L'
      induction L' with
      | nil => simp
      | cons a L' ih =>
        simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.cast_add,
          Nat.cast_one, add_smul, one_smul]
        abel
    rw [this, hlen]
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hkey : (M : ℝ)⁻¹ • (L.map v).sum - m = (M : ℝ)⁻¹ • (L.map fun j => v j - m).sum := by
    rw [hsum, smul_sub, smul_smul, inv_mul_cancel₀ hM0.ne', one_smul]
  rw [hkey, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hM0]
  have hn : ‖(L.map fun j => v j - m).sum‖ ≤ √(M : ℝ) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt (by simpa using hbound)
  have hsq : (M : ℝ) = √(M : ℝ) * √(M : ℝ) := (Real.mul_self_sqrt hM0.le).symm
  have hsqpos : 0 < √(M : ℝ) := Real.sqrt_pos.2 hM0
  calc (M : ℝ)⁻¹ * ‖(L.map fun j => v j - m).sum‖ ≤ (M : ℝ)⁻¹ * √(M : ℝ) :=
        mul_le_mul_of_nonneg_left hn (inv_nonneg.2 hM0.le)
    _ = 1 / √(M : ℝ) := by
        rw [eq_div_iff hsqpos.ne', mul_assoc, ← hsq, inv_mul_cancel₀ hM0.ne']

/-! ### The rounding variant

> If there are `s ≤ √M` candidates, one can instead round the masses to multiples of `1/M` by
> rounding down and then rounding up the largest remainders until the sum is one. Each mass
> changes by at most `1/M`, so the error is at most `s/M ≤ 1/√M`. Store multiplicities in binary.
-/

section Rounding

/-- `⌊M w_i⌋` as a natural number. -/
def floorMul (M : ℕ) (w : Fin s → ℚ) (i : Fin s) : ℕ := ⌊(M : ℚ) * w i⌋.toNat

/-- The remainder `M w_i − ⌊M w_i⌋`. -/
def remMul (M : ℕ) (w : Fin s → ℚ) (i : Fin s) : ℚ := (M : ℚ) * w i - floorMul M w i

/-- The indices rounded up: the first `M − ∑ ⌊M w_i⌋` indices in the order of decreasing remainder
(a stable sort, so ties are broken by index). -/
def roundUp (M : ℕ) (w : Fin s → ℚ) : List (Fin s) :=
  ((List.finRange s).mergeSort fun i j => decide (remMul M w j ≤ remMul M w i)).take
    (M - ∑ i, floorMul M w i)

/-- **The rounding variant of Lemma 1.1**: the multiplicity of candidate `i` (round `M w_i` down,
then round up the largest remainders until the multiplicities sum to `M`). -/
def roundMult (M : ℕ) (w : Fin s → ℚ) (i : Fin s) : ℕ :=
  floorMul M w i + if i ∈ roundUp M w then 1 else 0

variable {M : ℕ} {w : Fin s → ℚ}

theorem cast_floorMul (hw : ∀ i, 0 ≤ w i) (i : Fin s) :
    ((floorMul M w i : ℕ) : ℚ) = ((⌊(M : ℚ) * w i⌋ : ℤ) : ℚ) := by
  have h0 : 0 ≤ ⌊(M : ℚ) * w i⌋ := Int.floor_nonneg.2 (mul_nonneg (Nat.cast_nonneg _) (hw i))
  rw [floorMul, ← Int.cast_natCast, Int.toNat_of_nonneg h0]

theorem floorMul_le (hw : ∀ i, 0 ≤ w i) (i : Fin s) : (floorMul M w i : ℚ) ≤ M * w i := by
  rw [cast_floorMul hw]; exact Int.floor_le _

theorem lt_floorMul_add_one (hw : ∀ i, 0 ≤ w i) (i : Fin s) :
    (M : ℚ) * w i < floorMul M w i + 1 := by
  rw [cast_floorMul hw]; exact Int.lt_floor_add_one _

theorem sum_floorMul_le (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    ∑ i, floorMul M w i ≤ M := by
  have : (∑ i, floorMul M w i : ℚ) ≤ M := by
    calc (∑ i, floorMul M w i : ℚ) ≤ ∑ i, (M : ℚ) * w i := sum_le_sum fun i _ => floorMul_le hw i
      _ = M := by rw [← mul_sum, hw1, mul_one]
  exact_mod_cast this

theorem sub_sum_floorMul_le (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    M - ∑ i, floorMul M w i ≤ s := by
  have hs : 0 < s := by
    rcases Nat.eq_zero_or_pos s with rfl | h
    · simp at hw1
    · exact h
  have : (M : ℚ) < ∑ i, floorMul M w i + s := by
    have hne : (univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs⟩, mem_univ _⟩
    calc (M : ℚ) = ∑ i, (M : ℚ) * w i := by rw [← mul_sum, hw1, mul_one]
      _ < ∑ i, ((floorMul M w i : ℚ) + 1) :=
          sum_lt_sum_of_nonempty hne fun i _ => lt_floorMul_add_one hw i
      _ = ∑ i, floorMul M w i + s := by rw [sum_add_distrib]; simp
  have : M < ∑ i, floorMul M w i + s := by exact_mod_cast this
  omega

theorem roundUp_nodup (M : ℕ) (w : Fin s → ℚ) : (roundUp M w).Nodup :=
  ((List.mergeSort_perm _ _).nodup_iff.2 (List.nodup_finRange s)).sublist (List.take_sublist _ _)

theorem length_roundUp (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    (roundUp M w).length = M - ∑ i, floorMul M w i := by
  rw [roundUp, List.length_take, List.length_mergeSort, List.length_finRange]
  exact min_eq_left (sub_sum_floorMul_le hw hw1)

/-- The multiplicities sum to `M`. -/
theorem sum_roundMult (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    ∑ i, roundMult M w i = M := by
  simp only [roundMult, sum_add_distrib]
  have h1 : ∑ i : Fin s, (if i ∈ roundUp M w then 1 else 0) = (roundUp M w).length := by
    have hf : (univ.filter fun i => i ∈ roundUp M w) = (roundUp M w).toFinset := by
      ext i; simp
    rw [sum_boole, hf, List.toFinset_card_of_nodup (roundUp_nodup M w)]
    simp
  rw [h1, length_roundUp hw hw1]
  have := sum_floorMul_le (M := M) hw hw1
  omega

/-- Each mass changes by at most `1/M`: `|k_i − M w_i| ≤ 1`. -/
theorem abs_roundMult_sub_le (hw : ∀ i, 0 ≤ w i) (i : Fin s) :
    |(roundMult M w i : ℝ) - M * w i| ≤ 1 := by
  have h1 : ((floorMul M w i : ℚ) : ℝ) ≤ (M : ℝ) * w i := by
    exact_mod_cast floorMul_le hw i
  have h2 : (M : ℝ) * w i < ((floorMul M w i : ℚ) : ℝ) + 1 := by
    exact_mod_cast lt_floorMul_add_one hw i
  push_cast at h1 h2
  rw [abs_le]
  unfold roundMult
  split_ifs <;> push_cast <;> constructor <;> linarith

/-- **Rounding variant, error bound**: with the multiplicities `k_i` (`∑ k_i = M`),
`‖∑ (k_i/M) v_i − ∑ w_i v_i‖ ≤ s/M`. -/
theorem norm_round_sub_le (hM : 1 ≤ M) (w : Fin s → ℚ) (v : Fin s → E) (hv : ∀ i, ‖v i‖ ≤ 1)
    (hw0 : ∀ i, 0 ≤ w i) :
    ‖∑ i, ((roundMult M w i : ℝ) / M) • v i - ∑ i, (w i : ℝ) • v i‖ ≤ s / M := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ i, ‖((roundMult M w i : ℝ) / M) • v i - (w i : ℝ) • v i‖ ≤ 1 / M := by
    intro i
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    have hk : |(roundMult M w i : ℝ) / M - w i| ≤ 1 / M := by
      rw [show (roundMult M w i : ℝ) / M - w i = ((roundMult M w i : ℝ) - M * w i) / M by
        field_simp, abs_div, abs_of_pos hM0]
      exact div_le_div_of_nonneg_right (abs_roundMult_sub_le hw0 i) hM0.le
    calc |(roundMult M w i : ℝ) / M - w i| * ‖v i‖ ≤ (1 / M) * 1 :=
          mul_le_mul hk (hv i) (norm_nonneg _) (by positivity)
      _ = 1 / M := mul_one _
  calc ∑ i, ‖((roundMult M w i : ℝ) / M) • v i - (w i : ℝ) • v i‖ ≤ ∑ _i : Fin s, 1 / (M : ℝ) :=
        sum_le_sum fun i _ => this i
    _ = s / M := by simp [div_eq_mul_inv]

/-- **Rounding variant of Lemma 1.1**: if `s ≤ √M`, the error is at most `1/√M`. -/
theorem norm_round_sub_le_sqrt (hM : 1 ≤ M) (hs : (s : ℝ) ≤ √(M : ℝ)) (w : Fin s → ℚ)
    (v : Fin s → E) (hv : ∀ i, ‖v i‖ ≤ 1) (hw0 : ∀ i, 0 ≤ w i) :
    ‖∑ i, ((roundMult M w i : ℝ) / M) • v i - ∑ i, (w i : ℝ) • v i‖ ≤ 1 / √(M : ℝ) := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hsq : 0 < √(M : ℝ) := Real.sqrt_pos.2 hM0
  refine (norm_round_sub_le hM w v hv hw0).trans ?_
  calc (s : ℝ) / M ≤ √(M : ℝ) / M := div_le_div_of_nonneg_right hs hM0.le
    _ = 1 / √(M : ℝ) := by
        rw [div_eq_div_iff hM0.ne' hsq.ne', one_mul, Real.mul_self_sqrt hM0.le]

end Rounding

end Analysis

end CriticalCounting.Walks
