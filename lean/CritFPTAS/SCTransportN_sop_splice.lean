import CritFPTAS.SCTransportStmts
import CritFPTAS.sngreenFinal
import CritFPTAS.Walks

/-!
# SC-TRANSPORT-A node [SPL] `sop_splice`: proof

The statement of `sop_splice_proof` is `SPLStmt d` (`SCTransportStmts.lean`), the Prop form of the
frozen node `SCTransport.sop_splice` (`SCTransportNodes.lean:167`). Source, transport.md §2: "such
that `G_j V₀ ≤ C(1+j)^5 V₀` … The splice of `G_jG_l` keeps the initial part of the first path and
final part of the second after their first meeting along the first path. The discarded paths with
their common endpoints cost at most the absolute bubble … A retained path of length `k` has at most
`j+1` choices of the splice along it, and `1+k ≤ (1+j)(1+l)`. This proves the asserted comparison
for `𝒮h`." No `may_assume` hypotheses. Imports only the sorry-free `SCTransportStmts` (hence
`SCTransportDefs`) and root modules.

## Proof (`C = B`, `B = max(B_d, 0)` with `B_d` the bubble constant of `Walks.green_square_sum`)

Fix `x, z` and write `a_l = (1+l)^{-4}`, `u_l = Σ_y G_j(x,y) G_l(y,z)`, `g_k = G_k(x,z)`,
`K = (j+1)B`.
* **Splice of partial sums** (one `SCGreen.splice_le` per cutoff `m`, not per length `l`):
  `Σ_{l ≤ m} u_l = Σ_y G_j(x,y) G_{≤m}(y,z) ≤ Σ_y G_{≤j}(x,y) G_{≤m}(y,z)
   ≤ (min(j,m)+1) B G_{≤j+m}(x,z) ≤ K Σ_{k ≤ j+m} g_k`.
* **Summation by parts with a shifted weight** (`abel_shift_le`): if `a` is antitone and
  nonnegative and `Σ_{l<n} u_l ≤ K Σ_{k<n+j} g_k` for all `n`, then
  `Σ_{l<n} a_l u_l ≤ K Σ_{k<n+j} a_{k∸j} g_k`. (Proved by induction on `n` with the invariant
  `Σ_{l<n} a_l u_l ≤ K Σ_{k<n+j} a_{k∸j} g_k − a_n (K Σ_{k<n+j} g_k − Σ_{l<n} u_l)`; the step is
  `(a_n − a_{n+1})(K T_{n+1} − S_{n+1}) ≥ 0`.) The increments `a_m − a_{m+1} ≍ (1+m)^{-5}` are
  what avoids the loss of one power of `1+k` of a per-`l` splice (SCGREEN-design §10 C-9); this
  replaces the dyadic blocks of the hint by the exact Abel transform.
* **Shift of the weight**: `1+k ≤ (1+j)(1+(k∸j))`, so `a_{k∸j} ≤ (1+j)^4 a_k`; and `g_k = 0` for
  `k ≥ |V|` (`SCPos0.greenLen_eq_zero_of_card_le`).
* Multiply by `h(z) ≥ 0` and sum over `z`: `G_j 𝒮h(x) ≤ K (1+j)^4 𝒮h(x) = B (1+j)^5 𝒮h(x)`.

Reused: `Walks.green_square_sum`, `SCGreen.splice_le`, `SCGreen.greenLe_nonneg`,
`SCPos0.greenLen_le_greenLe`, `SCPos0.greenLen_nonneg`, `SCPos0.greenLen_eq_zero_of_card_le`; the
proof of `greenLe_eq_sum_greenLen` follows `SCPos0.sum_greenLen`. Helper lemmas live in the
namespace `SCTransport.SPLAux` (no clash with the other round-1 node files at assembly).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCTransport

open Finset Walks

namespace SPLAux

/-! ## Summation by parts with a shifted weight -/

/-- The invariant of the induction: with `S_n = Σ_{l<n} u_l`, `T_n = Σ_{k<n+j} g_k` and
`S_n ≤ K T_n` for all `n`,
`Σ_{l<n} a_l u_l ≤ K Σ_{k<n+j} a_{k∸j} g_k − a_n (K T_n − S_n)`. -/
theorem abel_shift_inv (a u g : ℕ → ℝ) (j : ℕ) (K : ℝ) (ha : ∀ n, a (n + 1) ≤ a n)
    (hS : ∀ n, ∑ l ∈ range n, u l ≤ K * ∑ k ∈ range (n + j), g k) (n : ℕ) :
    ∑ l ∈ range n, a l * u l ≤
      K * ∑ k ∈ range (n + j), a (k - j) * g k
        - a n * (K * ∑ k ∈ range (n + j), g k - ∑ l ∈ range n, u l) := by
  induction n with
  | zero =>
    have hc : ∀ k ∈ range (0 + j), a (k - j) * g k = a 0 * g k := by
      intro k hk
      rw [mem_range] at hk
      rw [Nat.sub_eq_zero_of_le (by omega)]
    rw [sum_congr rfl hc, ← mul_sum]
    simp only [range_zero, sum_empty, sub_zero]
    have : K * (a 0 * ∑ k ∈ range (0 + j), g k) - a 0 * (K * ∑ k ∈ range (0 + j), g k) = 0 := by
      ring
    linarith
  | succ n ih =>
    have e : n + 1 + j = (n + j) + 1 := by omega
    have hb : a (n + j - j) = a n := by rw [Nat.add_sub_cancel]
    have h1 := hS (n + 1)
    rw [e, sum_range_succ, sum_range_succ] at h1
    rw [e, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, hb]
    have h2 := ha n
    nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h1)]

/-- **Summation by parts with a shifted weight.** If `a ≥ 0` is antitone and the partial sums
satisfy `Σ_{l<n} u_l ≤ K Σ_{k<n+j} g_k` for every `n`, then
`Σ_{l<n} a_l u_l ≤ K Σ_{k<n+j} a_{k∸j} g_k`. -/
theorem abel_shift_le (a u g : ℕ → ℝ) (j : ℕ) (K : ℝ) (ha : ∀ n, a (n + 1) ≤ a n)
    (ha0 : ∀ n, 0 ≤ a n) (hS : ∀ n, ∑ l ∈ range n, u l ≤ K * ∑ k ∈ range (n + j), g k)
    (n : ℕ) :
    ∑ l ∈ range n, a l * u l ≤ K * ∑ k ∈ range (n + j), a (k - j) * g k := by
  have h := abel_shift_inv a u g j K ha hS n
  have h1 := hS n
  have h2 := ha0 n
  nlinarith [mul_nonneg h2 (sub_nonneg.2 h1)]

/-! ## The weight `a_l = (1+l)^{-4}` -/

/-- `a_{l+1} ≤ a_l`. -/
theorem wt_succ_le (l : ℕ) :
    (((1 : ℝ) + ((l + 1 : ℕ) : ℝ)) ^ 4)⁻¹ ≤ (((1 : ℝ) + (l : ℝ)) ^ 4)⁻¹ := by
  have h0 : (0 : ℝ) < (1 + (l : ℝ)) ^ 4 := by positivity
  refine inv_anti₀ h0 (pow_le_pow_left₀ (by positivity) ?_ 4)
  push_cast
  linarith

/-- `1 + k ≤ (1+j)(1+(k∸j))`. -/
theorem one_add_le_mul (j k : ℕ) :
    (1 : ℝ) + (k : ℝ) ≤ (1 + (j : ℝ)) * (1 + ((k - j : ℕ) : ℝ)) := by
  rcases le_or_gt k j with hkj | hkj
  · rw [Nat.sub_eq_zero_of_le hkj]
    have : (k : ℝ) ≤ j := by exact_mod_cast hkj
    simp only [Nat.cast_zero, add_zero, mul_one]
    linarith
  · rw [Nat.cast_sub hkj.le]
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    have hk : (j : ℝ) ≤ k := by exact_mod_cast hkj.le
    nlinarith [mul_nonneg hj (sub_nonneg.2 hk)]

/-- `a_{k∸j} ≤ (1+j)^4 a_k`. -/
theorem wt_shift_le (j k : ℕ) :
    (((1 : ℝ) + ((k - j : ℕ) : ℝ)) ^ 4)⁻¹ ≤ (1 + (j : ℝ)) ^ 4 * (((1 : ℝ) + (k : ℝ)) ^ 4)⁻¹ := by
  have hm : (0 : ℝ) < (1 + ((k - j : ℕ) : ℝ)) ^ 4 := by positivity
  have hk : (0 : ℝ) < (1 + (k : ℝ)) ^ 4 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hk, inv_mul_le_iff₀ hm, ← mul_pow, mul_comm _ (1 + (j : ℝ))]
  exact pow_le_pow_left₀ (by positivity) (one_add_le_mul j k) 4

/-! ## Green functions with a length cutoff as partial sums -/

section green

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- `G_{≤m} = Σ_{k ≤ m} G_k` (as `SCPos0.sum_greenLen`). -/
theorem greenLe_eq_sum_greenLen (m : ℕ) (x y : V) :
    SCGreen.greenLe G d m x y = ∑ k ∈ range (m + 1), greenLen G d k x y := by
  unfold SCGreen.greenLe greenLen
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_ite_eq (range (m + 1)) p.1.length]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

/-- The splice of partial sums: for `B ≥ 0` bounding the squared Green rows and every `n`,
`Σ_{l<n} Σ_y G_j(x,y) G_l(y,z) ≤ (j+1) B Σ_{k<n+j} G_k(x,z)`. -/
theorem partial_splice {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ x, ∑ y, greenFn G d x y ^ 2 ≤ B)
    (j : ℕ) (x z : V) (n : ℕ) :
    ∑ l ∈ range n, ∑ y, greenLen G d j x y * greenLen G d l y z ≤
      (((j : ℝ) + 1) * B) * ∑ k ∈ range (n + j), greenLen G d k x z := by
  rcases n with _ | m
  · simp only [range_zero, sum_empty]
    exact mul_nonneg (by positivity) (sum_nonneg fun k _ => SCPos0.greenLen_nonneg G d k x z)
  · have e1 : ∑ l ∈ range (m + 1), ∑ y, greenLen G d j x y * greenLen G d l y z =
        ∑ y, greenLen G d j x y * SCGreen.greenLe G d m y z := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [greenLe_eq_sum_greenLen, Finset.mul_sum]
    have e2 : m + 1 + j = j + m + 1 := by omega
    rw [e1, e2, ← greenLe_eq_sum_greenLen]
    calc ∑ y, greenLen G d j x y * SCGreen.greenLe G d m y z
        ≤ ∑ y, SCGreen.greenLe G d j x y * SCGreen.greenLe G d m y z :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right
            (SCPos0.greenLen_le_greenLe G d j x y) (SCGreen.greenLe_nonneg G d m y z)
      _ ≤ (((min j m : ℕ) : ℝ) + 1) * B * SCGreen.greenLe G d (j + m) x z :=
          SCGreen.splice_le hB j m x z
      _ ≤ ((j : ℝ) + 1) * B * SCGreen.greenLe G d (j + m) x z := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hB0)
            (SCGreen.greenLe_nonneg G d (j + m) x z)
          have : ((min j m : ℕ) : ℝ) ≤ j := by exact_mod_cast min_le_left j m
          linarith

end green

end SPLAux

open SPLAux in
/-- **[SPL] The splice bound for `𝒮`** (frozen node `SCTransport.sop_splice`,
`SCTransportNodes.lean:167`; statement `SPLStmt d`). transport.md §2: "such that
`G_j V₀ ≤ C(1+j)^5 V₀` … A retained path of length `k` has at most `j+1` choices of the splice
along it, and `1+k ≤ (1+j)(1+l)`. This proves the asserted comparison for `𝒮h`." -/
theorem sop_splice_proof {d : ℕ} (hd : 2 ≤ d) : SPLStmt d := by
  obtain ⟨B₀, hB₀⟩ := green_square_sum.{0} d hd
  refine ⟨max B₀ 0, le_max_right _ _, fun V _ _ G _ hdeg h hh j x => ?_⟩
  set B := max B₀ 0 with hBdef
  have hB0 : 0 ≤ B := le_max_right _ _
  have hB : ∀ x, ∑ y, greenFn G d x y ^ 2 ≤ B := fun x => le_trans (hB₀ V G hdeg x) (le_max_left _ _)
  set n := Fintype.card V with hn
  set K : ℝ := ((j : ℝ) + 1) * B with hK
  -- the weight
  let a : ℕ → ℝ := fun l => (((1 : ℝ) + (l : ℝ)) ^ 4)⁻¹
  have ha : ∀ l, a (l + 1) ≤ a l := fun l => by
    simpa only [a, Nat.cast_add, Nat.cast_one] using wt_succ_le l
  have ha0 : ∀ l, 0 ≤ a l := fun l => by positivity
  -- the pointwise comparison at fixed `z`
  have key : ∀ z : V, ∑ l ∈ range n, a l * ∑ y, greenLen G d j x y * greenLen G d l y z ≤
      K * (1 + (j : ℝ)) ^ 4 * ∑ k ∈ range n, a k * greenLen G d k x z := by
    intro z
    have h1 := abel_shift_le a (fun l => ∑ y, greenLen G d j x y * greenLen G d l y z)
      (fun k => greenLen G d k x z) j K ha ha0
      (fun n => partial_splice G d hB0 hB j x z n) n
    refine le_trans h1 ?_
    have hK0 : 0 ≤ K := mul_nonneg (by positivity) hB0
    have hmain : ∑ k ∈ range (n + j), a (k - j) * greenLen G d k x z ≤
        (1 + (j : ℝ)) ^ 4 * ∑ k ∈ range n, a k * greenLen G d k x z := ?_
    · calc K * ∑ k ∈ range (n + j), a (k - j) * greenLen G d k x z
          ≤ K * ((1 + (j : ℝ)) ^ 4 * ∑ k ∈ range n, a k * greenLen G d k x z) :=
            mul_le_mul_of_nonneg_left hmain hK0
        _ = K * (1 + (j : ℝ)) ^ 4 * ∑ k ∈ range n, a k * greenLen G d k x z := by ring
    have hsub : ∑ k ∈ range n, a k * greenLen G d k x z =
        ∑ k ∈ range (n + j), a k * greenLen G d k x z := by
      refine Finset.sum_subset (Finset.range_mono (Nat.le_add_right n j)) fun k _ hk => ?_
      rw [Finset.mem_range, not_lt] at hk
      rw [SCPos0.greenLen_eq_zero_of_card_le G d hk, mul_zero]
    rw [hsub, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (wt_shift_le j k) (SCPos0.greenLen_nonneg G d k x z)
  -- the two sum interchanges
  have hL : ∑ y, greenLen G d j x y * Sop G d h y =
      ∑ z, h z * ∑ l ∈ range n, a l * ∑ y, greenLen G d j x y * greenLen G d l y z := by
    unfold Sop
    simp_rw [Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    conv_lhs => arg 2; ext l; rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun y _ => ?_
    simp only [a]
    ring
  have hR : Sop G d h x = ∑ z, h z * ∑ k ∈ range n, a k * greenLen G d k x z := by
    unfold Sop
    simp_rw [Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [a]
    ring
  rw [hL, hR, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  have hz := mul_le_mul_of_nonneg_left (key z) (hh z)
  have e : B * (1 + (j : ℝ)) ^ 5 = K * (1 + (j : ℝ)) ^ 4 := by rw [hK]; ring
  calc h z * ∑ l ∈ range n, a l * ∑ y, greenLen G d j x y * greenLen G d l y z
      ≤ h z * (K * (1 + (j : ℝ)) ^ 4 * ∑ k ∈ range n, a k * greenLen G d k x z) := hz
    _ = B * (1 + (j : ℝ)) ^ 5 * (h z * ∑ k ∈ range n, a k * greenLen G d k x z) := by
        rw [e]; ring

/-- Statement check: the frozen text of `SCTransport.sop_splice` (`SCTransportNodes.lean:167`),
copied verbatim, is closed by `sop_splice_proof` (the `rfl` check against `type_of%` of the frozen
node is in the scratch file of the report, since the skeleton may not be imported here). -/
example {d : ℕ} (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (h : V → ℝ), (∀ y, 0 ≤ h y) → ∀ (j : ℕ) (x : V),
        ∑ y, greenLen G d j x y * Sop G d h y ≤ C * (1 + (j : ℝ)) ^ 5 * Sop G d h x :=
  sop_splice_proof hd

end SCTransport
end CritFPTAS
