import CriticalCounting.Walks.Ising.Departures.Basic

/-!
# Walks/Ising/Propagate: the one-step error recursion (2.7)

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §2.2
(`paper/critical-counting-walks.pdf`).

> Write `e_a(S) = ‖F̂_a(S) − F_a(S)‖₁`. ... Subtract the two fixed point equations for `U*_ab`
> and `U_ab`. Multiply the input error by `U*_ab` in the retry term. Indeed for the input error
> `g = F̂_b(S+v) − F_b(S+v)` we have
>   `‖P_S g − Q_cb g_c U*_ab‖₁ ≤ ‖P_S g‖₁ + |g_c| ≤ ‖g‖₁ = e_b(S+v)`.
> The continuation error is multiplied by at most `p_ab(S)`. Moving it to the left gives
>   `e_a(S) ≤ ∑_b Q_ab (δ_ab(S) + e_b(S+v)/(1 − p_ab(S)))   (v ∉ S)`.          (2.7)
> Immediate exits are exact.

and (§2.1, Compression) "The update preserves the unit `ℓ¹` ball since the direct and retry
coordinates of the input are disjoint."

## Main results

* `Valid.l1_contStar_le`: `‖U*_ab(S)‖₁ ≤ 1` (for `Q_ab ≠ 0`, `head a ∉ S`, `‖F̂_b(S+v)‖₁ ≤ 1`).
* `U_eq_contStar`, `Valid.l1_U_le`: `U = U*[F]`, hence `‖U_ab(S)‖₁ ≤ 1` (§2.1: "Both vectors have
  `ℓ¹` norm at most one").
* `Valid.l1_contStar_sub_U_le`: `‖U*_ab(S) − U_ab(S)‖₁ ≤ e_b(S+v)/(1 − p_ab(S))`.
* `Valid.propagate`: (2.7).
* `Assembled.eq_F_of_mem`: immediate exits are exact.
* `Valid.abs_ratio_sub_le`: the error of the insertion ratio (2.5) computed from `F̂` is at most
  `e_{b₀}({x})`.

## Deviations from the paper

* (2.7) is proved for every frozen set `S` with `head a ∉ S`; the standing assumption
  `tail a ∈ S` is not used.
* The retry term is the sum over all `c ≠ a` (as in `Net.lean`); the bound `‖P_S g‖₁ + |g_c|`
  becomes `‖P_S g‖₁ + ∑_{c≠a, head c = v} |g_c|` (`Valid.abs_retrySum_le'`).  Mathematically only
  `Q_cb ≤ 1` is needed for that bound (the Lean lemma is derived from the sharper
  `Valid.abs_retrySum_le`, which uses `Q_cb ≤ 1 − 1/d`).
* The positivity of the divisor of `U*` and `‖U*‖₁ ≤ 1` need `Q_ab ≠ 0` (so that the retry
  darts `c` with `Q_cb ≠ 0` all have head `v`, disjoint from the darts into `S`); for `Q_ab = 0`
  the turn has weight `0` in (2.7) and nothing is claimed.
* The paper's "continuation error is multiplied by at most `p_ab(S)`" is implemented as: the
  signed divisor `1 + ∑_{c≠a} Q_cb [F_b(S+v)]_c` is at least `1 − p_ab(S)` (`Valid.signedDiv_ge`).
-/

noncomputable section

open Finset

namespace CriticalCounting.Walks.Ising

namespace TurnNet

variable {V D : Type*} [DecidableEq V] [Fintype V] [Fintype D] [DecidableEq D]
variable {N : TurnNet V D ℝ} {d : ℕ}

/-- `U_ab(S)` in solved form with the signed divisor `1 + ∑_{c≠a} Q_cb [F_b(S+v)]_c`. -/
theorem U_eq (S : Finset V) (a b : D) :
    N.U S a b = (1 + ∑ c ∈ univ.erase a, N.Q c b * N.F (insert (N.head a) S) b c)⁻¹ •
      N.projS S (N.F (insert (N.head a) S) b) := by
  simp only [U, cont, F, neg_one_mul, sub_neg_eq_add]

/-- The exact continuation is the fixed point `U*` with the exact input: `U = U*[F]`. -/
theorem U_eq_contStar (S : Finset V) (a b : D) : N.U S a b = N.contStar N.F S a b :=
  U_eq S a b

/-- Immediate exits are exact: `F̂_a(S) = F_a(S) = r_a e_a` when `head a ∈ S`. -/
theorem Assembled.eq_F_of_mem {Fh : Finset V → D → D → ℝ} {Uh : Finset V → D → D → D → ℝ}
    (hA : N.Assembled Fh Uh) {S : Finset V} {a : D} (ha : N.head a ∈ S) : Fh S a = N.F S a := by
  rw [hA S a, if_pos ha]
  simp only [F]
  rw [firstHit_of_mem N _ _ ha]

namespace Valid

omit [Fintype V] in
/-- The update preserves the unit `ℓ¹` ball: `‖U*_ab(S)‖₁ ≤ 1` and its divisor is positive. -/
theorem l1_contStar_le (hN : N.Valid d) {Fh : Finset V → D → D → ℝ} {S : Finset V} {a b : D}
    (ha : N.head a ∉ S) (hab : N.Q a b ≠ 0) (hFh : l1 (Fh (insert (N.head a) S) b) ≤ 1) :
    0 < 1 + ∑ c ∈ univ.erase a, N.Q c b * Fh (insert (N.head a) S) b c ∧
      l1 (N.contStar Fh S a b) ≤ 1 := by
  set G := Fh (insert (N.head a) S) b
  have hm := hN.abs_retrySum_le hab G
  have hdisj := N.l1_projS_add_retryMass_le ha G
  have hm0 := N.retryMass_nonneg a G
  have hP0 := l1_nonneg (N.projS S G)
  have hq0 := hN.q_nonneg
  have hq1 := hN.q_lt_one
  have hneg := neg_abs_le (∑ c ∈ univ.erase a, N.Q c b * G c)
  have hα : 1 - N.retryMass a G ≤ 1 + ∑ c ∈ univ.erase a, N.Q c b * G c := by nlinarith
  have hαpos : 0 < 1 + ∑ c ∈ univ.erase a, N.Q c b * G c := by nlinarith
  refine ⟨hαpos, ?_⟩
  change l1 ((1 + ∑ c ∈ univ.erase a, N.Q c b * G c)⁻¹ • N.projS S G) ≤ 1
  rw [l1_smul, abs_of_pos (inv_pos.2 hαpos)]
  exact (inv_mul_le_iff₀ hαpos).2 (by linarith)

/-- "Both vectors have `ℓ¹` norm at most one" for `U_ab(S)` (`v ∉ S`, `Q_ab ≠ 0`), and the signed
divisor of `U_ab(S)` is positive. -/
theorem l1_U_le (hN : N.Valid d) {S : Finset V} {a b : D} (ha : N.head a ∉ S)
    (hab : N.Q a b ≠ 0) : l1 (N.U S a b) ≤ 1 := by
  rw [U_eq_contStar]
  exact (hN.l1_contStar_le ha hab (hN.l1_F_le _ _)).2

/-- The continuation error: `‖U*_ab(S) − U_ab(S)‖₁ ≤ e_b(S+v)/(1 − p_ab(S))`. -/
theorem l1_contStar_sub_U_le (hN : N.Valid d) {Fh : Finset V → D → D → ℝ} {S : Finset V}
    {a b : D} (ha : N.head a ∉ S) (hab : N.Q a b ≠ 0)
    (hFh : l1 (Fh (insert (N.head a) S) b) ≤ 1) :
    l1 (N.contStar Fh S a b - N.U S a b) ≤
      l1 (Fh (insert (N.head a) S) b - N.F (insert (N.head a) S) b) / (1 - N.retry S a b) := by
  set G := Fh (insert (N.head a) S) b with hG
  set F' := N.F (insert (N.head a) S) b with hF'
  set σh := ∑ c ∈ univ.erase a, N.Q c b * G c with hσh
  set σ := ∑ c ∈ univ.erase a, N.Q c b * F' c with hσ
  obtain ⟨hαpos, hUs1⟩ := hN.l1_contStar_le ha hab hFh
  rw [← hσh] at hαpos
  have hβ : 1 - N.retry S a b ≤ 1 + σ := (hN.signedDiv_ge hab S).1
  have hp : 0 < 1 - N.retry S a b := hN.one_sub_retry_pos hab S
  have hβpos : 0 < 1 + σ := hp.trans_le hβ
  have hUs : N.contStar Fh S a b = (1 + σh)⁻¹ • N.projS S G := rfl
  have hU : N.U S a b = (1 + σ)⁻¹ • N.projS S F' := U_eq S a b
  have hid : (1 + σ) • (N.contStar Fh S a b - N.U S a b) =
      N.projS S (G - F') - (σh - σ) • N.contStar Fh S a b := by
    rw [hUs, hU, projS_sub]
    funext e
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp
    ring
  have h1 : (1 + σ) * l1 (N.contStar Fh S a b - N.U S a b) ≤
      l1 (N.projS S (G - F')) + |σh - σ| := by
    calc (1 + σ) * l1 (N.contStar Fh S a b - N.U S a b)
        = l1 ((1 + σ) • (N.contStar Fh S a b - N.U S a b)) := by
          rw [l1_smul, abs_of_pos hβpos]
      _ = l1 (N.projS S (G - F') - (σh - σ) • N.contStar Fh S a b) := by rw [hid]
      _ ≤ l1 (N.projS S (G - F')) + l1 ((σh - σ) • N.contStar Fh S a b) := l1_sub_le _ _
      _ = l1 (N.projS S (G - F')) + |σh - σ| * l1 (N.contStar Fh S a b) := by rw [l1_smul]
      _ ≤ l1 (N.projS S (G - F')) + |σh - σ| := by
          have := abs_nonneg (σh - σ)
          nlinarith
  have h2 : σh - σ = ∑ c ∈ univ.erase a, N.Q c b * (G - F') c := by
    simp only [hσh, hσ, Pi.sub_apply, mul_sub, sum_sub_distrib]
  have h3 : |σh - σ| ≤ N.retryMass a (G - F') := h2 ▸ hN.abs_retrySum_le' hab (G - F')
  have h4 := N.l1_projS_add_retryMass_le ha (G - F')
  rw [le_div_iff₀ hp]
  have h5 : l1 (N.contStar Fh S a b - N.U S a b) * (1 - N.retry S a b) ≤
      l1 (N.contStar Fh S a b - N.U S a b) * (1 + σ) :=
    mul_le_mul_of_nonneg_left hβ (l1_nonneg _)
  linarith

/-- **(2.7)**: for `head a ∉ S`,
`e_a(S) ≤ ∑_b Q_ab (δ_ab(S) + e_b(S+v)/(1 − p_ab(S)))`, `δ_ab(S) = ‖Û_ab(S) − U*_ab(S)‖₁`. -/
theorem propagate (hN : N.Valid d) {Fh : Finset V → D → D → ℝ}
    {Uh : Finset V → D → D → D → ℝ} (hA : N.Assembled Fh Uh) (hFh : ∀ S a, l1 (Fh S a) ≤ 1)
    {S : Finset V} {a : D} (ha : N.head a ∉ S) :
    l1 (Fh S a - N.F S a) ≤ ∑ b, N.Q a b * (N.localErr Fh Uh S a b +
      l1 (Fh (insert (N.head a) S) b - N.F (insert (N.head a) S) b) / (1 - N.retry S a b)) := by
  have hFh_eq : Fh S a = N.r a • ∑ b, N.Q a b • Uh S a b := by rw [hA S a, if_neg ha]
  have hF_eq : N.F S a = N.r a • ∑ b, N.Q a b • N.U S a b := by
    simp only [F]
    rw [firstHit_of_notMem N _ _ ha]
    rfl
  have hdiff : Fh S a - N.F S a = N.r a • ∑ b, N.Q a b • (Uh S a b - N.U S a b) := by
    rw [hFh_eq, hF_eq, ← smul_sub, ← sum_sub_distrib]
    simp_rw [smul_sub]
  rw [hdiff, l1_smul]
  refine (mul_le_of_le_one_left (l1_nonneg _) (hN.r_abs a)).trans
    ((l1_sum_le _ _).trans (sum_le_sum fun b _ => ?_))
  rw [l1_smul, abs_of_nonneg (hN.Q_nonneg a b)]
  by_cases hab : N.Q a b = 0
  · simp [hab]
  · refine mul_le_mul_of_nonneg_left ?_ (hN.Q_nonneg a b)
    calc l1 (Uh S a b - N.U S a b)
        ≤ l1 (Uh S a b - N.contStar Fh S a b) + l1 (N.contStar Fh S a b - N.U S a b) :=
          l1_sub_triangle _ _ _
      _ ≤ N.localErr Fh Uh S a b +
          l1 (Fh (insert (N.head a) S) b - N.F (insert (N.head a) S) b) / (1 - N.retry S a b) :=
          add_le_add le_rfl (hN.l1_contStar_sub_U_le ha hab (hFh _ _))

/-- **The insertion ratio from `F̂`** (for the final assembly): with `0 ≤ Q ≤ 1`,
`|ratio x c₀ b₀ − (1 + Q_{c₀b₀} [F̂_{b₀}({x})]_{c₀})| ≤ ‖F̂_{b₀}({x}) − F_{b₀}({x})‖₁`. -/
theorem abs_ratio_sub_le (hN : N.Valid d) (Fh : Finset V → D → D → ℝ) (x : V) (c₀ b₀ : D) :
    |N.ratio x c₀ b₀ - (1 + N.Q c₀ b₀ * Fh {x} b₀ c₀)| ≤ l1 (Fh {x} b₀ - N.F {x} b₀) := by
  have : N.ratio x c₀ b₀ - (1 + N.Q c₀ b₀ * Fh {x} b₀ c₀) =
      N.Q c₀ b₀ * -((Fh {x} b₀ - N.F {x} b₀) c₀) := by
    simp only [ratio, Pi.sub_apply]
    ring
  rw [this, abs_mul, abs_neg, abs_of_nonneg (hN.Q_nonneg _ _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hN.Q_le_one _ _)).trans (abs_le_l1 _ _)

end Valid

end TurnNet

end CriticalCounting.Walks.Ising
