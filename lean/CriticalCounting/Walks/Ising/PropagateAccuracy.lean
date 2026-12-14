import CriticalCounting.Walks.Ising.Departures
import CriticalCounting.Walks.Ising.Propagate
import CriticalCounting.Walks.Ising.PropagateWalk

/-!
# Walks/Ising/PropagateAccuracy: the insertion error bound (2.8)

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §2.1–§2.2
(`paper/critical-counting-walks.pdf`, TeX lines ~146–185).

> (§2.1, Compression) Fix a turn at `v`. Restrict to `|S| = h` with the predecessor in `S` and
> `v ∉ S`. ... the local error `δ_ab = ‖Û_ab − U*_ab‖₁` satisfies
>   `0 ≤ δ_ab ≤ 2,   ‖δ_ab‖_{2,µ_h} ≤ (1 − 1/d)^J + d √(D/M) =: η`.                 (2.6)
> Set `δ_ab = 0` outside the indicated sets.
>
> (§2.2) ... `e_a(S) ≤ ∑_b Q_ab (δ_ab(S) + e_b(S+v)/(1 − p_ab(S)))  (v ∉ S)`.           (2.7)
> Immediate exits are exact. Iterating follows a raw walk up to its first repeat. ...
> The exponent conjugate to `r` is `q = d + 1`. By (2.6), `‖δ_ab‖_{q,µ_h} ≤ 2 η^{2/q}`. At depth
> `h` in (2.7) the preceding set has law dominated by `µ_h`, and the multiplier uses only the
> first `h − 1` turns. Bound it by the product through `h`. Hölder's inequality and Lemma 2.2,
> summed over `N` depths and `A` possible turns, bound the insertion error by
>   `2 d² N A η^{2/(d+1)}`.                                                          (2.8)

## Proof

* `Valid.err_le_unroll`: unrolling (2.7) (`Valid.propagate`) along raw prefixes with distinct new
  heads, from any state `(S, a)` with `tail a ∈ S`:
  `e_a(S) ≤ ∑_{k < |V| − |S|} wsum (Q (1 − p)⁻¹) k g S a`, where the payoff
  `g S a = ∑_b Q_ab δ̃_ab(S)` uses the local error restricted to indicated sets (`indErr`).
  The restriction is free: along nonzero turns the tail of the current dart is frozen.
* `Valid.errPay_le`, `Valid.errKernel_le`, `wsum_holder`: Hölder with `r = 1 + 1/d`,
  `q = d + 1`, one step per turn; the last turn's multiplier `(1 − p)⁻¹ ≥ 1` is inserted ("bound
  it by the product through `h`"), so the `r`-side is `moment r (k + 1) {x} b₀ ≤ d²`
  (`Valid.wsum_moment`, Lemma 2.2 `Valid.moment_le_sq`).
* `Valid.wsum_indErr_le`: the `q`-side; by `wsum_card` the set at depth `k` has exactly `k + 1`
  elements, so `δ̃` is the paper's restriction at level `h = k + 1`; the prefix sum is dominated
  by `µ_{k+1}` (`Valid.wsum_Q_le_setLaw`), and `δ̃^{d+1} ≤ 2^{d−1} δ̃²` turns the hypothesis on
  `‖δ̃‖_{2,µ_h}` into `∑_{a,b} Q_ab ‖δ̃_ab‖_{q,µ_h}^q ≤ A 2^{d−1} η²`.
* `rpow_bound`: `(A 2^{d−1} η²)^{1/q} ≤ 2 A η^{2/q}`.
* `Valid.accuracy` (**(2.8)**): `‖F̂_{b₀}({x}) − F_{b₀}({x})‖₁ ≤ 2 d² |V| A η^{2/(d+1)}`.
* `Valid.ratio_accuracy`: the same bound for the insertion ratio (2.5) computed from `F̂`
  (via `Valid.abs_ratio_sub_le` of `Walks/Ising/Propagate.lean`).

## Deviations from the paper

* The hypotheses are exactly what the proof uses: `F̂` is assembled from `Û` (`Assembled`),
  `‖F̂_a(S)‖₁ ≤ 1` for all `S, a`, `tail b₀ = x`, `η ≥ 0`, `δ_ab(S) ≤ 2` on indicated sets for
  turns with `Q_ab ≠ 0`, and for every level `h ≥ 1` and turn with `Q_ab ≠ 0`
  `∑_S µ_h(S) δ̃_ab(S)² ≤ η²` with `δ̃ = 1_{Indicated h} δ`.  The paper's `head b₀ ≠ x` is not
  needed (if `head b₀ = x` the left side is `0`).
* The paper sums over `N` depths; the proof only needs the `|V| − 1` depths `k = 0, …, |V| − 2`
  (sets of size `1, …, |V| − 1`), and the constant is stated with `N = |V|` (`Fintype.card V`).
* "The preceding set has law dominated by `µ_h`" is implemented as
  `P(S_k = S, a_k = a) ≤ µ_{k+1}(S)` for every dart `a` (the walk with distinct heads is the
  raw walk restricted, `Q_ab ≤ 1` on the last step); the resulting sum over arrival darts is the
  paper's sum over the `A` possible turns.  The factor `A^{1/q}` produced by Hölder is bounded by
  `A` (as in the paper), and `(d²)^{1/r}` by `d²`.
* `A = N.turnCount` counts ordered pairs `(a, b)` with `Q_ab ≠ 0`.
-/

noncomputable section

open Finset

namespace CriticalCounting.Walks.Ising

namespace TurnNet

variable {V D : Type*} [DecidableEq V] [Fintype V] [Fintype D] [DecidableEq D]

/-- `Indicated` is decidable (it is a conjunction of decidable facts). -/
instance instDecidableIndicated (N : TurnNet V D ℝ) (h : ℕ) (S : Finset V) (a : D) :
    Decidable (N.Indicated h S a) :=
  inferInstanceAs (Decidable (S.card = h ∧ N.tail a ∈ S ∧ N.head a ∉ S))

/-- The error multiplier of (2.7): `Q_ab (1 − p_ab(S))⁻¹`. -/
def errKernel (N : TurnNet V D ℝ) (S : Finset V) (a b : D) : ℝ :=
  N.Q a b * (1 - N.retry S a b)⁻¹

/-- The local error restricted to the indicated sets at level `h` (the paper's "set `δ_ab = 0`
outside the indicated sets"). -/
def indErr (N : TurnNet V D ℝ) (Fh : Finset V → D → D → ℝ) (Uh : Finset V → D → D → D → ℝ)
    (h : ℕ) (S : Finset V) (a b : D) : ℝ :=
  if N.Indicated h S a then N.localErr Fh Uh S a b else 0

/-- The local-error payoff at the state `(S, a)`: `∑_b Q_ab δ̃_ab(S)` with `δ̃` restricted to the
indicated sets at level `|S|`. -/
def errPay (N : TurnNet V D ℝ) (Fh : Finset V → D → D → ℝ) (Uh : Finset V → D → D → D → ℝ)
    (S : Finset V) (a : D) : ℝ :=
  ∑ b, N.Q a b * N.indErr Fh Uh S.card S a b

variable {N : TurnNet V D ℝ} {d : ℕ}

omit [Fintype V] in
theorem indErr_nonneg (Fh : Finset V → D → D → ℝ) (Uh : Finset V → D → D → D → ℝ) (h : ℕ)
    (S : Finset V) (a b : D) : 0 ≤ N.indErr Fh Uh h S a b := by
  unfold indErr
  split_ifs
  · exact l1_nonneg _
  · exact le_rfl

/-- A finite-dimensional exponent identity: `(Q t^{−r})^{1/r} Q^{1/q} = Q t⁻¹` for conjugate
`r, q` and `Q, t ≥ 0`. -/
theorem rpow_split {r q Q t : ℝ} (hrq : r.HolderConjugate q) (hQ : 0 ≤ Q) (ht : 0 ≤ t) :
    (Q * t ^ (-r)) ^ (1 / r) * Q ^ (1 / q) = Q * t⁻¹ := by
  have hr0 : r ≠ 0 := hrq.ne_zero
  rw [Real.mul_rpow hQ (Real.rpow_nonneg ht _), ← Real.rpow_mul ht,
    show -r * (1 / r) = -1 by field_simp, Real.rpow_neg_one]
  have h1 : 1 / r + 1 / q = 1 := by simpa using hrq.one_div_add_one_div
  calc Q ^ (1 / r) * t⁻¹ * Q ^ (1 / q) = Q ^ (1 / r + 1 / q) * t⁻¹ := by
        rw [Real.rpow_add' hQ (by rw [h1]; norm_num)]
        ring
    _ = Q * t⁻¹ := by rw [h1, Real.rpow_one]

/-- `r = 1 + 1/d` and `q = d + 1` are Hölder conjugate. -/
theorem holderConjugate_d (hd : (0 : ℝ) < d) :
    (1 + 1 / (d : ℝ)).HolderConjugate ((d : ℝ) + 1) := by
  have hd1 : (0 : ℝ) < d + 1 := by linarith
  refine ⟨?_, by positivity, hd1⟩
  have : (1 + 1 / (d : ℝ)) = ((d : ℝ) + 1) / d := by field_simp
  rw [this, inv_div]
  field_simp

/-- The numerical step: `(A 2^{d−1} η²)^{1/(d+1)} ≤ 2 A η^{2/(d+1)}`. -/
theorem rpow_bound (A : ℕ) (d : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    ((A : ℝ) * (2 ^ (d - 1) * η ^ 2)) ^ (1 / ((d : ℝ) + 1)) ≤
      2 * A * η ^ ((2 : ℝ) / ((d : ℝ) + 1)) := by
  have hq : (0 : ℝ) < d + 1 := by positivity
  have he0 : (0 : ℝ) ≤ 1 / ((d : ℝ) + 1) := by positivity
  have he1 : 1 / ((d : ℝ) + 1) ≤ 1 := by
    rw [div_le_one hq]
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  rw [Real.mul_rpow (Nat.cast_nonneg _) (by positivity), Real.mul_rpow (by positivity)
    (by positivity)]
  have hA : (A : ℝ) ^ (1 / ((d : ℝ) + 1)) ≤ A := by
    rcases Nat.eq_zero_or_pos A with h | h
    · subst h
      rw [Nat.cast_zero, Real.zero_rpow (by positivity)]
    · exact Real.rpow_le_self_of_one_le (by exact_mod_cast h) he1
  have h2 : ((2 : ℝ) ^ (d - 1)) ^ (1 / ((d : ℝ) + 1)) ≤ 2 := by
    calc ((2 : ℝ) ^ (d - 1)) ^ (1 / ((d : ℝ) + 1))
        ≤ ((2 : ℝ) ^ (d + 1)) ^ (1 / ((d : ℝ) + 1)) :=
          Real.rpow_le_rpow (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega)) he0
      _ = 2 := by
          have := Real.pow_rpow_inv_natCast (x := (2 : ℝ)) (by norm_num) (Nat.succ_ne_zero d)
          rw [one_div]
          push_cast at this
          exact this
  have h3 : (η ^ 2) ^ (1 / ((d : ℝ) + 1)) = η ^ ((2 : ℝ) / ((d : ℝ) + 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hη]
    congr 1
    push_cast
    ring
  rw [h3]
  have hηp : 0 ≤ η ^ ((2 : ℝ) / ((d : ℝ) + 1)) := Real.rpow_nonneg hη _
  have hA0 : (0 : ℝ) ≤ (A : ℝ) ^ (1 / ((d : ℝ) + 1)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  calc (A : ℝ) ^ (1 / ((d : ℝ) + 1)) *
        (((2 : ℝ) ^ (d - 1)) ^ (1 / ((d : ℝ) + 1)) * η ^ ((2 : ℝ) / ((d : ℝ) + 1)))
      ≤ A * (2 * η ^ ((2 : ℝ) / ((d : ℝ) + 1))) :=
        mul_le_mul hA (mul_le_mul_of_nonneg_right h2 hηp) (by positivity) (Nat.cast_nonneg _)
    _ = 2 * A * η ^ ((2 : ℝ) / ((d : ℝ) + 1)) := by ring

/-- `y^{d+1} ≤ 2^{d−1} y²` for `0 ≤ y ≤ 2` and `d ≥ 1`. -/
theorem pow_succ_le_of_le_two {y : ℝ} (hy0 : 0 ≤ y) (hy2 : y ≤ 2) {d : ℕ} (hd : 1 ≤ d) :
    y ^ (d + 1) ≤ 2 ^ (d - 1) * y ^ 2 := by
  have : y ^ (d + 1) = y ^ (d - 1) * y ^ 2 := by
    rw [← pow_add]
    congr 1
    omega
  rw [this]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy0 hy2 _) (by positivity)

namespace Valid

theorem errKernel_nonneg (hN : N.Valid d) (S : Finset V) (a b : D) : 0 ≤ N.errKernel S a b :=
  mul_nonneg (hN.Q_nonneg a b) (inv_nonneg.2 (sub_nonneg.2 (hN.retry_le_one S a b)))

omit [Fintype V] in
theorem errPay_nonneg (hN : N.Valid d) (Fh : Finset V → D → D → ℝ)
    (Uh : Finset V → D → D → D → ℝ) (S : Finset V) (a : D) : 0 ≤ N.errPay Fh Uh S a :=
  sum_nonneg fun b _ => mul_nonneg (hN.Q_nonneg a b) (indErr_nonneg _ _ _ _ _ _)

/-- **Unrolling (2.7)** along raw prefixes with distinct new heads: for `tail a ∈ S`,
`e_a(S) ≤ ∑_{k < |V| − |S|} wsum (Q (1 − p)⁻¹) k g S a` with `g = errPay` (local errors restricted
to indicated sets). -/
theorem err_le_unroll (hN : N.Valid d) {Fh : Finset V → D → D → ℝ}
    {Uh : Finset V → D → D → D → ℝ} (hA : N.Assembled Fh Uh) (hFh : ∀ S a, l1 (Fh S a) ≤ 1)
    (S : Finset V) (a : D) (ha : N.tail a ∈ S) :
    l1 (Fh S a - N.F S a) ≤ ∑ k ∈ range (Fintype.card V - S.card),
      N.wsum N.errKernel k (N.errPay Fh Uh) S a := by
  revert a
  refine frozen_induction (P := fun S => ∀ a, N.tail a ∈ S → l1 (Fh S a - N.F S a) ≤
    ∑ k ∈ range (Fintype.card V - S.card), N.wsum N.errKernel k (N.errPay Fh Uh) S a)
    (fun S ih => ?_) S
  intro a ha
  have hW := hN.errKernel_nonneg
  have hg := hN.errPay_nonneg Fh Uh
  by_cases hv : N.head a ∈ S
  · rw [hA.eq_F_of_mem hv, sub_self]
    simp only [l1, Pi.zero_apply, abs_zero, sum_const_zero]
    exact sum_nonneg fun k _ => wsum_nonneg hW hg k S a
  · have hcard : (insert (N.head a) S).card = S.card + 1 := card_insert_of_notMem hv
    have hle : (insert (N.head a) S).card ≤ Fintype.card V := card_le_univ _
    have hn : Fintype.card V - S.card = (Fintype.card V - (insert (N.head a) S).card) + 1 := by
      omega
    have hδ : ∀ b, N.localErr Fh Uh S a b = N.indErr Fh Uh S.card S a b := fun b => by
      unfold indErr
      rw [if_pos ⟨rfl, ha, hv⟩]
    rw [hn, sum_range_succ']
    refine (hN.propagate hA hFh hv).trans ?_
    calc ∑ b, N.Q a b * (N.localErr Fh Uh S a b +
          l1 (Fh (insert (N.head a) S) b - N.F (insert (N.head a) S) b) / (1 - N.retry S a b))
        = ∑ b, N.errKernel S a b *
            l1 (Fh (insert (N.head a) S) b - N.F (insert (N.head a) S) b) +
          N.errPay Fh Uh S a := by
          rw [errPay, ← sum_add_distrib]
          refine sum_congr rfl fun b _ => ?_
          rw [hδ b, errKernel, div_eq_mul_inv]
          ring
      _ ≤ ∑ b, N.errKernel S a b * ∑ k ∈ range (Fintype.card V - (insert (N.head a) S).card),
            N.wsum N.errKernel k (N.errPay Fh Uh) (insert (N.head a) S) b +
          N.errPay Fh Uh S a := by
          refine add_le_add_left (sum_le_sum fun b _ => ?_) _
          by_cases hab : N.Q a b = 0
          · simp [errKernel, hab]
          · have htb : N.tail b ∈ insert (N.head a) S := by
              rw [hN.Q_support a b hab]
              exact mem_insert_self _ _
            exact mul_le_mul_of_nonneg_left (ih _ hv b htb) (hW _ _ _)
      _ = ∑ k ∈ range (Fintype.card V - (insert (N.head a) S).card),
            N.wsum N.errKernel (k + 1) (N.errPay Fh Uh) S a +
          N.wsum N.errKernel 0 (N.errPay Fh Uh) S a := by
          rw [wsum_zero]
          congr 1
          simp_rw [wsum_succ, if_neg hv, mul_sum]
          rw [sum_comm]

/-- The `r`-side of Hölder: the prefix sum with kernel `Q (1 − p)^{−z}` and payoff `moment z m`
is `moment z (k + m)`. -/
theorem wsum_moment (z : ℝ) (m k : ℕ) (S : Finset V) (a : D) :
    N.wsum (fun S a b => N.Q a b * (1 - N.retry S a b) ^ (-z)) k (N.moment z m) S a =
      N.moment z (k + m) S a := by
  induction k generalizing S a with
  | zero => rw [wsum_zero, zero_add]
  | succ k ih =>
    rw [wsum_succ, show k + 1 + m = (k + m) + 1 by omega, moment]
    split_ifs
    · rfl
    · exact sum_congr rfl fun b _ => by rw [ih, mul_assoc]

/-- The kernel split of Hölder: `Q (1 − p)⁻¹ = (Q (1 − p)^{−r})^{1/r} Q^{1/q}`. -/
theorem errKernel_le (hN : N.Valid d) (S : Finset V) (a b : D) :
    N.errKernel S a b ≤
      (N.Q a b * (1 - N.retry S a b) ^ (-(1 + 1 / (d : ℝ)))) ^ (1 / (1 + 1 / (d : ℝ))) *
        N.Q a b ^ (1 / ((d : ℝ) + 1)) :=
  (rpow_split (holderConjugate_d hN.d_pos) (hN.Q_nonneg a b)
    (sub_nonneg.2 (hN.retry_le_one S a b))).symm.le

/-- The pointwise Hölder step at the last turn ("bound the multiplier by the product through
`h`"): `∑_b Q_ab δ̃_ab ≤ (moment r 1)^{1/r} (∑_b Q_ab δ̃_ab^q)^{1/q}`. -/
theorem errPay_le (hN : N.Valid d) (Fh : Finset V → D → D → ℝ)
    (Uh : Finset V → D → D → D → ℝ) (S : Finset V) (a : D) :
    N.errPay Fh Uh S a ≤ N.moment (1 + 1 / (d : ℝ)) 1 S a ^ (1 / (1 + 1 / (d : ℝ))) *
      (∑ b, N.Q a b * N.indErr Fh Uh S.card S a b ^ (d + 1)) ^ (1 / ((d : ℝ) + 1)) := by
  have hrq := holderConjugate_d hN.d_pos
  have hpos : 0 ≤ ∑ b, N.Q a b * N.indErr Fh Uh S.card S a b ^ (d + 1) :=
    sum_nonneg fun b _ => mul_nonneg (hN.Q_nonneg a b) (pow_nonneg (indErr_nonneg _ _ _ _ _ _) _)
  by_cases hv : N.head a ∈ S
  · have h0 : N.errPay Fh Uh S a = 0 := by
      refine sum_eq_zero fun b _ => ?_
      have : ¬ N.Indicated S.card S a := fun hI => hI.2.2 hv
      simp [indErr, this]
    rw [h0]
    exact mul_nonneg (Real.rpow_nonneg (hN.moment_nonneg _ _ _ _) _) (Real.rpow_nonneg hpos _)
  · have hm : N.moment (1 + 1 / (d : ℝ)) 1 S a =
        ∑ b, N.Q a b * (1 - N.retry S a b) ^ (-(1 + 1 / (d : ℝ))) * 1 := by
      rw [moment, if_neg hv]
      rfl
    rw [hm]
    refine le_trans ?_ (holder_step univ hrq
      (W₀ := fun b => N.errKernel S a b)
      (W₁ := fun b => N.Q a b * (1 - N.retry S a b) ^ (-(1 + 1 / (d : ℝ))))
      (W₂ := fun b => N.Q a b) (X₀ := fun b => N.indErr Fh Uh S.card S a b)
      (X₁ := fun _ => 1) (X₂ := fun b => N.indErr Fh Uh S.card S a b ^ (d + 1))
      (fun b => mul_nonneg (hN.Q_nonneg a b)
        (Real.rpow_nonneg (sub_nonneg.2 (hN.retry_le_one S a b)) _))
      (fun b => hN.Q_nonneg a b) (fun b => indErr_nonneg _ _ _ _ _ _) (fun _ => zero_le_one)
      (fun b => pow_nonneg (indErr_nonneg _ _ _ _ _ _) _) (fun b => hN.errKernel_le S a b)
      (fun b => ?_))
    · refine sum_le_sum fun b _ => ?_
      by_cases hab : N.Q a b = 0
      · simp [errKernel, hab]
      · have hp := hN.one_sub_retry_pos hab S
        have hp1 : 1 - N.retry S a b ≤ 1 := by linarith [hN.retry_nonneg S a b]
        have h1 : 1 ≤ (1 - N.retry S a b)⁻¹ := (one_le_inv₀ hp).2 hp1
        simp only [errKernel]
        have h2 : N.Q a b * 1 ≤ N.Q a b * (1 - N.retry S a b)⁻¹ :=
          mul_le_mul_of_nonneg_left h1 (hN.Q_nonneg a b)
        rw [mul_one] at h2
        exact mul_le_mul_of_nonneg_right h2 (indErr_nonneg _ _ _ _ _ _)
    · rw [Real.one_rpow, one_mul]
      have := Real.pow_rpow_inv_natCast (indErr_nonneg (N := N) Fh Uh S.card S a b)
        (Nat.succ_ne_zero d)
      push_cast at this
      rw [one_div, this]

/-- The `q`-side: the raw prefix sum of `∑_b Q_ab δ̃_ab^{d+1}` over `k` turns from `({x}, b₀)` is
at most `A 2^{d−1} η²` (domination by `µ_{k+1}` and `δ̃^{d+1} ≤ 2^{d−1} δ̃²`). -/
theorem wsum_indErr_le (hN : N.Valid d) {Fh : Finset V → D → D → ℝ}
    {Uh : Finset V → D → D → D → ℝ} {x : V} {b₀ : D} {η : ℝ}
    (hδ2 : ∀ h S a b, N.Indicated h S a → N.Q a b ≠ 0 → N.localErr Fh Uh S a b ≤ 2)
    (hL2 : ∀ h, 1 ≤ h → ∀ a b, N.Q a b ≠ 0 →
      ∑ S, N.setLaw x b₀ h S * (if N.Indicated h S a then N.localErr Fh Uh S a b else 0) ^ 2 ≤
        η ^ 2)
    (k : ℕ) :
    N.wsum (fun _ a b => N.Q a b) k
        (fun S a => ∑ b, N.Q a b * N.indErr Fh Uh S.card S a b ^ (d + 1)) {x} b₀ ≤
      N.turnCount * (2 ^ (d - 1) * η ^ 2) := by
  have hd1 : 1 ≤ d := by have := hN.two_le; omega
  rw [wsum_card (N := N) _ _ k {x} b₀, card_singleton]
  have hg0 : ∀ S a, 0 ≤ (if S.card = 1 + k then
      ∑ b, N.Q a b * N.indErr Fh Uh S.card S a b ^ (d + 1) else 0) := fun S a => by
    split_ifs
    · exact sum_nonneg fun b _ => mul_nonneg (hN.Q_nonneg a b)
        (pow_nonneg (indErr_nonneg _ _ _ _ _ _) _)
    · exact le_rfl
  refine (hN.wsum_Q_le_setLaw hg0 x b₀ k).trans ?_
  have hpt : ∀ (S : Finset V) a, (if S.card = 1 + k then
      ∑ b, N.Q a b * N.indErr Fh Uh S.card S a b ^ (d + 1) else 0) ≤
      ∑ b, N.Q a b * N.indErr Fh Uh (k + 1) S a b ^ (d + 1) := fun S a => by
    split_ifs with hS
    · rw [hS, add_comm]
    · exact sum_nonneg fun b _ => mul_nonneg (hN.Q_nonneg a b)
        (pow_nonneg (indErr_nonneg _ _ _ _ _ _) _)
  calc ∑ S', N.setLaw x b₀ (k + 1) S' * ∑ a', (if S'.card = 1 + k then
        ∑ b, N.Q a' b * N.indErr Fh Uh S'.card S' a' b ^ (d + 1) else 0)
      ≤ ∑ S', N.setLaw x b₀ (k + 1) S' *
          ∑ a', ∑ b, N.Q a' b * N.indErr Fh Uh (k + 1) S' a' b ^ (d + 1) :=
        sum_le_sum fun S' _ => mul_le_mul_of_nonneg_left (sum_le_sum fun a' _ => hpt S' a')
          (hN.setLaw_nonneg _ _ _ _)
    _ = ∑ a', ∑ b, N.Q a' b *
          ∑ S', N.setLaw x b₀ (k + 1) S' * N.indErr Fh Uh (k + 1) S' a' b ^ (d + 1) := by
        simp_rw [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun a' _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun b _ => sum_congr rfl fun S' _ => by ring
    _ ≤ ∑ a', ∑ b, (if N.Q a' b ≠ 0 then (2 : ℝ) ^ (d - 1) * η ^ 2 else 0) := by
        refine sum_le_sum fun a' _ => sum_le_sum fun b _ => ?_
        split_ifs with hab
        · have hbd : ∀ S', N.indErr Fh Uh (k + 1) S' a' b ^ (d + 1) ≤
              2 ^ (d - 1) * N.indErr Fh Uh (k + 1) S' a' b ^ 2 := fun S' => by
            refine pow_succ_le_of_le_two (indErr_nonneg _ _ _ _ _ _) ?_ hd1
            unfold indErr
            split_ifs with hI
            · exact hδ2 _ _ _ _ hI hab
            · norm_num
          have h1 : ∑ S', N.setLaw x b₀ (k + 1) S' * N.indErr Fh Uh (k + 1) S' a' b ^ (d + 1) ≤
              2 ^ (d - 1) * η ^ 2 :=
            calc ∑ S', N.setLaw x b₀ (k + 1) S' * N.indErr Fh Uh (k + 1) S' a' b ^ (d + 1)
                ≤ ∑ S', N.setLaw x b₀ (k + 1) S' *
                    (2 ^ (d - 1) * N.indErr Fh Uh (k + 1) S' a' b ^ 2) :=
                  sum_le_sum fun S' _ => mul_le_mul_of_nonneg_left (hbd S')
                    (hN.setLaw_nonneg _ _ _ _)
              _ = 2 ^ (d - 1) *
                    ∑ S', N.setLaw x b₀ (k + 1) S' * N.indErr Fh Uh (k + 1) S' a' b ^ 2 := by
                  rw [mul_sum]
                  exact sum_congr rfl fun S' _ => by ring
              _ ≤ 2 ^ (d - 1) * η ^ 2 :=
                  mul_le_mul_of_nonneg_left (hL2 (k + 1) (by omega) a' b hab) (by positivity)
          have h0 : 0 ≤ ∑ S', N.setLaw x b₀ (k + 1) S' *
              N.indErr Fh Uh (k + 1) S' a' b ^ (d + 1) :=
            sum_nonneg fun S' _ => mul_nonneg (hN.setLaw_nonneg _ _ _ _)
              (pow_nonneg (indErr_nonneg _ _ _ _ _ _) _)
          calc N.Q a' b * ∑ S', N.setLaw x b₀ (k + 1) S' *
                N.indErr Fh Uh (k + 1) S' a' b ^ (d + 1)
              ≤ 1 * ∑ S', N.setLaw x b₀ (k + 1) S' * N.indErr Fh Uh (k + 1) S' a' b ^ (d + 1) :=
                mul_le_mul_of_nonneg_right (hN.Q_le_one a' b) h0
            _ ≤ 2 ^ (d - 1) * η ^ 2 := by rw [one_mul]; exact h1
        · simp [not_not.1 hab]
    _ = N.turnCount * (2 ^ (d - 1) * η ^ 2) := by
        rw [turnCount, ← Fintype.sum_prod_type'
          (f := fun a b => if N.Q a b ≠ 0 then (2 : ℝ) ^ (d - 1) * η ^ 2 else 0),
          ← sum_filter, sum_const, nsmul_eq_mul]

/-- The bound at one depth `k`: `wsum (Q (1 − p)⁻¹) k g {x} b₀ ≤ d² · 2 A η^{2/(d+1)}`. -/
theorem depth_le (hN : N.Valid d) {Fh : Finset V → D → D → ℝ}
    {Uh : Finset V → D → D → D → ℝ} {x : V} {b₀ : D} {η : ℝ} (hη : 0 ≤ η)
    (hδ2 : ∀ h S a b, N.Indicated h S a → N.Q a b ≠ 0 → N.localErr Fh Uh S a b ≤ 2)
    (hL2 : ∀ h, 1 ≤ h → ∀ a b, N.Q a b ≠ 0 →
      ∑ S, N.setLaw x b₀ h S * (if N.Indicated h S a then N.localErr Fh Uh S a b else 0) ^ 2 ≤
        η ^ 2)
    (k : ℕ) :
    N.wsum N.errKernel k (N.errPay Fh Uh) {x} b₀ ≤
      (d : ℝ) ^ 2 * (2 * N.turnCount * η ^ ((2 : ℝ) / ((d : ℝ) + 1))) := by
  have hrq := holderConjugate_d hN.d_pos
  have hr0 : (0 : ℝ) ≤ 1 / (1 + 1 / (d : ℝ)) := hrq.one_div_nonneg
  have hr1 : 1 / (1 + 1 / (d : ℝ)) ≤ 1 := by
    rw [div_le_one hrq.pos]
    have : (0 : ℝ) ≤ 1 / (d : ℝ) := by have := hN.d_pos; positivity
    linarith
  have hq0 : (0 : ℝ) ≤ 1 / ((d : ℝ) + 1) := hrq.symm.one_div_nonneg
  have hf₂ : ∀ (S : Finset V) a,
      0 ≤ ∑ b, N.Q a b * N.indErr Fh Uh S.card S a b ^ (d + 1) := fun S a =>
    sum_nonneg fun b _ => mul_nonneg (hN.Q_nonneg a b) (pow_nonneg (indErr_nonneg _ _ _ _ _ _) _)
  have hH := wsum_holder (N := N) hrq (W₀ := N.errKernel)
    (W₁ := fun S a b => N.Q a b * (1 - N.retry S a b) ^ (-(1 + 1 / (d : ℝ))))
    (W₂ := fun _ a b => N.Q a b) (f₀ := N.errPay Fh Uh) (f₁ := N.moment (1 + 1 / (d : ℝ)) 1)
    (f₂ := fun S a => ∑ b, N.Q a b * N.indErr Fh Uh S.card S a b ^ (d + 1))
    hN.errKernel_nonneg
    (fun S a b => mul_nonneg (hN.Q_nonneg a b)
      (Real.rpow_nonneg (sub_nonneg.2 (hN.retry_le_one S a b)) _))
    (fun _ a b => hN.Q_nonneg a b) hN.errKernel_le (hN.errPay_nonneg Fh Uh)
    (hN.moment_nonneg _ 1) hf₂ (hN.errPay_le Fh Uh) k {x} b₀
  rw [wsum_moment] at hH
  refine hH.trans ?_
  have hM := hN.moment_le_sq (k + 1) {x} b₀
  have hM0 := hN.moment_nonneg (1 + 1 / (d : ℝ)) (k + 1) {x} b₀
  have hd2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by
    have := hN.two_le_d
    nlinarith
  have h1 : N.moment (1 + 1 / (d : ℝ)) (k + 1) {x} b₀ ^ (1 / (1 + 1 / (d : ℝ))) ≤ (d : ℝ) ^ 2 :=
    (Real.rpow_le_rpow hM0 hM hr0).trans (Real.rpow_le_self_of_one_le hd2 hr1)
  have hS0 := wsum_nonneg (N := N) (fun _ a b => hN.Q_nonneg a b) hf₂ k {x} b₀
  have h2 : N.wsum (fun _ a b => N.Q a b) k
      (fun S a => ∑ b, N.Q a b * N.indErr Fh Uh S.card S a b ^ (d + 1)) {x} b₀ ^
        (1 / ((d : ℝ) + 1)) ≤ 2 * N.turnCount * η ^ ((2 : ℝ) / ((d : ℝ) + 1)) :=
    (Real.rpow_le_rpow hS0 (hN.wsum_indErr_le hδ2 hL2 k) hq0).trans (rpow_bound _ d hη)
  exact mul_le_mul h1 h2 (Real.rpow_nonneg hS0 _) (by positivity)

/-- **(2.8)**: the insertion error.  If `F̂` is assembled from `Û` with `‖F̂‖₁ ≤ 1`, the local
errors are at most `2` on indicated sets, and for every level `h ≥ 1` and turn `Q_ab ≠ 0`
`‖1_{Indicated h} δ_ab‖²_{2,µ_h} ≤ η²`, then
`‖F̂_{b₀}({x}) − F_{b₀}({x})‖₁ ≤ 2 d² N A η^{2/(d+1)}` with `N = |V|` and `A` the number of
turns. -/
theorem accuracy (hN : N.Valid d) {Fh : Finset V → D → D → ℝ}
    {Uh : Finset V → D → D → D → ℝ} (hA : N.Assembled Fh Uh) (hFh : ∀ S a, l1 (Fh S a) ≤ 1)
    {x : V} {b₀ : D} (hb₀ : N.tail b₀ = x) {η : ℝ} (hη : 0 ≤ η)
    (hδ2 : ∀ h S a b, N.Indicated h S a → N.Q a b ≠ 0 → N.localErr Fh Uh S a b ≤ 2)
    (hL2 : ∀ h, 1 ≤ h → ∀ a b, N.Q a b ≠ 0 →
      ∑ S, N.setLaw x b₀ h S * (if N.Indicated h S a then N.localErr Fh Uh S a b else 0) ^ 2 ≤
        η ^ 2) :
    l1 (Fh {x} b₀ - N.F {x} b₀) ≤
      2 * (d : ℝ) ^ 2 * Fintype.card V * N.turnCount * η ^ ((2 : ℝ) / ((d : ℝ) + 1)) := by
  have hu := hN.err_le_unroll hA hFh {x} b₀ (by rw [hb₀]; exact mem_singleton_self x)
  rw [card_singleton] at hu
  refine hu.trans ?_
  have hηp : 0 ≤ η ^ ((2 : ℝ) / ((d : ℝ) + 1)) := Real.rpow_nonneg hη _
  have hB : 0 ≤ (d : ℝ) ^ 2 * (2 * N.turnCount * η ^ ((2 : ℝ) / ((d : ℝ) + 1))) := by
    positivity
  calc ∑ k ∈ range (Fintype.card V - 1), N.wsum N.errKernel k (N.errPay Fh Uh) {x} b₀
      ≤ ∑ k ∈ range (Fintype.card V - 1),
          (d : ℝ) ^ 2 * (2 * N.turnCount * η ^ ((2 : ℝ) / ((d : ℝ) + 1))) :=
        sum_le_sum fun k _ => hN.depth_le hη hδ2 hL2 k
    _ = ((Fintype.card V - 1 : ℕ) : ℝ) *
          ((d : ℝ) ^ 2 * (2 * N.turnCount * η ^ ((2 : ℝ) / ((d : ℝ) + 1)))) := by
        rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ (Fintype.card V : ℝ) *
          ((d : ℝ) ^ 2 * (2 * N.turnCount * η ^ ((2 : ℝ) / ((d : ℝ) + 1)))) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le _ _) hB
    _ = 2 * (d : ℝ) ^ 2 * Fintype.card V * N.turnCount * η ^ ((2 : ℝ) / ((d : ℝ) + 1)) := by
        ring

/-- **The insertion error** ((2.5) with (2.8)): under the hypotheses of `Valid.accuracy`, the
insertion ratio computed from `F̂` is within `2 d² N A η^{2/(d+1)}` of the exact ratio (2.5). -/
theorem ratio_accuracy (hN : N.Valid d) {Fh : Finset V → D → D → ℝ}
    {Uh : Finset V → D → D → D → ℝ} (hA : N.Assembled Fh Uh) (hFh : ∀ S a, l1 (Fh S a) ≤ 1)
    {x : V} {c₀ b₀ : D} (hb₀ : N.tail b₀ = x) {η : ℝ} (hη : 0 ≤ η)
    (hδ2 : ∀ h S a b, N.Indicated h S a → N.Q a b ≠ 0 → N.localErr Fh Uh S a b ≤ 2)
    (hL2 : ∀ h, 1 ≤ h → ∀ a b, N.Q a b ≠ 0 →
      ∑ S, N.setLaw x b₀ h S * (if N.Indicated h S a then N.localErr Fh Uh S a b else 0) ^ 2 ≤
        η ^ 2) :
    |N.ratio x c₀ b₀ - (1 + N.Q c₀ b₀ * Fh {x} b₀ c₀)| ≤
      2 * (d : ℝ) ^ 2 * Fintype.card V * N.turnCount * η ^ ((2 : ℝ) / ((d : ℝ) + 1)) :=
  (hN.abs_ratio_sub_le Fh x c₀ b₀).trans (hN.accuracy hA hFh hb₀ hη hδ2 hL2)

end Valid

end TurnNet

end CriticalCounting.Walks.Ising
