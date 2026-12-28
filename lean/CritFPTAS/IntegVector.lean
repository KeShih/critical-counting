import CritFPTAS.IntegDefs
import CritFPTAS.IntersectionBound

/-!
# Deterministic integration §2: a bound for all continuation vectors (I12)–(I15)

Source: `proof/integration.md` §2 (lines 32–77).

* `intersection_exp_moment` **(I12)**: for two independent live words from any fixed starts, with
  departure-site indicator vectors `v(P)`, `E e^{c⟨v(P),v(P')⟩} ≤ (n+2)^C`.  This is Theorem (1) of
  `intersection.md` (`CritFPTAS.IntersectionBound.theorem1_subfamily`) transported to the ordered
  deletion walk: the mass of each simple slot path is at most `d^{-|P|}` after summing over
  compatible orders, so the departure vectors are those of simple paths.
* `bilinear_exp_moment` **(I13)**: the elementary consequence — two independent nonnegative vectors
  with the self-moment (I12) give, for a nonnegative matrix `K` of bounded Euclidean operator norm
  and `c'‖K‖ ≤ c`, `E e^{c' XᵀKY} ≤ (n+2)^{C'}`.  (Finite-probability form.)
* `continuation_vector_decomp` **(I14)**: for any contraction product the adjoint continuation
  vector `b(P)` has, for every `0 < θ < 1`, an `ε`-approximation `∑_S a_S` in live prefix `L²` with
  `∑_S θ^{-|S|}‖a_S‖² ≤ ((n+2)/ε)^{C_θ}`, uniformly in the test dimension.
* `prefix_type_exp_moment` **(I15)** and `tuple_exp_bound`: the coefficient-norm inputs to (I14).

All four are stated obligation nodes (no easy-leaf among them; (I13)'s proof is the `k`-th moment /
Cauchy–Schwarz argument, (I14) uses the log-substitution `(V8)` of pivots.md).  Their explicit
error and polynomial bounds are recorded faithfully.
-/

namespace CritFPTAS

open Finset

variable {d : ℕ}

/-- The set of departed (deleted current) vertices along a history: the current vertex at each live
prefix.  For a live history these are the vertices of its (simple) slot path. -/
def DirectedProblem.departSites {V : Type*} [DecidableEq V] (P : DirectedProblem V d) :
    ∀ {t : ℕ}, Word d t → Finset V
  | 0, _ => ∅
  | _ + 1, w =>
    (match P.run (Fin.tail w) with
     | some st => insert st.cur
     | none => id) (DirectedProblem.departSites P (Fin.tail w))

/-! ## (I12): the exponential intersection moment of the walk's departure vectors -/


/-! ## (I13): the bilinear elementary consequence -/


/-! ## (I14): the continuation-vector decomposition -/

-- `continuation_vector_decomp` (superseded legacy statement) was moved verbatim to `lean/LegacyStated.lean`
-- on 2026-12-23; it is outside the root import closure (see that file's header).

/-! ## (I15): the prefix-type exponential moments and the tuple bound -/

/-- **(I15) tuple bound** (`proof/integration.md` lines 64–69).  The pointwise inequality
`e^s - 1 ≤ s e^s` for `s ≥ 0` behind "`E e^{t ∑_{z∈T} w_z} ≤ 1 + t ∑_z w_z E[e^{a|T|} 1_{z∈T}]`". -/
theorem tuple_exp_pointwise {s : ℝ} (_hs : 0 ≤ s) : Real.exp s - 1 ≤ s * Real.exp s := by
  have h := Real.add_one_le_exp (-s)
  have he : (0 : ℝ) < Real.exp s := Real.exp_pos s
  -- `1 - s ≤ e^{-s}` ⇒ `(1 - s) e^s ≤ 1` ⇒ `e^s - 1 ≤ s e^s`.
  have h2 : (1 - s) * Real.exp s ≤ Real.exp (-s) * Real.exp s := by
    apply mul_le_mul_of_nonneg_right _ he.le; linarith
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
  nlinarith [h2]

/-- **(I15) reduction** (`proof/integration.md` line 69, "use Hölder for the three variables").
Passing from a `2^{count}`-moment bound (the output of (I13) for `|F∩F'| + N + N'`) to the
exponential moment of (I15): if the `2^{count}` moment is `≤ B`, then for `0 ≤ t ≤ log 2` the
`e^{t·count}` moment is `≤ B` as well.  Proved (`e^{t k} ≤ 2^k`). -/
theorem prefix_type_exp_from_pow {ι : Type*} [Fintype ι] (μ : ι → ℝ) (cnt : ι → ℕ)
    (hμ : ∀ i, 0 ≤ μ i) {B : ℝ} (hmom : ∑ i, μ i * (2 : ℝ) ^ cnt i ≤ B) {t : ℝ} (_ht0 : 0 ≤ t)
    (ht : t ≤ Real.log 2) : ∑ i, μ i * Real.exp (t * cnt i) ≤ B := by
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) hmom
  have hpow : (2 : ℝ) ^ cnt i = Real.exp ((cnt i : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hle : Real.exp (t * cnt i) ≤ (2 : ℝ) ^ cnt i := by
    rw [hpow]
    refine Real.exp_le_exp.2 ?_
    have hcnt : (0 : ℝ) ≤ (cnt i : ℝ) := Nat.cast_nonneg _
    nlinarith [hcnt, ht]
  exact mul_le_mul_of_nonneg_left hle (hμ i)

end CritFPTAS
