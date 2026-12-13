import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# D.2, step 6: the endpoint priority and the floor ledger

Paper (App. D.2, "Exact factors", last two paragraphs, and "Reroll"):

> For `h^fl_0 = e^{-A_0 L}` with any required fixed `A_0`,
> `Σ_i ‖U_i u‖² / (h_i + h^fl_0)^ν ≤ p ‖u‖²`.                           (H1)
> ... the R-product without numerical weights, tested on the event, has expected squared
> norm at most `p` times its probability to power `ν = 2σ = 1 − 4/Q` times `‖u‖²`.
> Use true fields also at artificial ends. From each designated start allow an exponentially
> rare transport end ... The remaining angular expansion at the first end uses individual
> factors throughout on that rare event, hence has squared norm `≤ p e^{−νA′L}‖u‖²`.
> Take `A′` large enough after `A_0` to pay the floor and all indices.
> [Reroll] Multiply by `(h_p + h^fl_0)^ν ≤ C_{A_0}(h_p + h^fl_0)` and absorb the floor by
> `A_0` large. ... Bad words cost the individual bound times the number of splits and their
> unnormalized raw mass in (G4).

Dependency table, step 6 (`hc-paper-audit/I-to-Forecast-dependency-table.md`) and the join
audit (`H1-U22-U14-join-audit.md`, §3): endpoint priority "(i) deterministic blockage with zero
response; (ii) first artificial transport score stop; (iii) target hit; (iv) genuine
exhaustion", so that a score–target tie belongs to the residual; `Q ≍ Λ`, `Q ≥ 8`,
`ν = 1 − 4/Q`, `f = e^{−A_0Λ}`, `A′ ≥ A_0 + 4` pays `n e^{−ν(A′−A_0)Λ}`; with `κ = (d+1)/d`,
`β_tr ≤ κ n e^{−A_b L}`, `f_* = κ n f + n β_tr`, `A_0 ≥ 2`, `A_b ≥ 3`, `n ≤ e^L`:
`n f_* ≤ 2κ` and `κ n β_tr + κ² n² f ≤ 2κ²`.

What is proved here (all real-number statements; no physical object is involved):
* `half_le_nu`, `nu_lt_one`, `nu_eq_two_sigma`: `ν = 2σ ∈ [1/2, 1)` for `Q ≥ 8`.
* `floor_rpow_le`: `(h + f)^ν ≤ f^{ν−1}(h + f) = e^{4A_0Λ/Q}(h + f)` for every `h ≥ 0` (the
  normalized-to-ordinary conversion `P_* = P_1 f^{ν−1}`, and the Reroll step
  `(h_p + h^fl)^ν ≤ C_{A_0}(h_p + h^fl)`); `conv_le_const`: under `Q ≥ cΛ` the factor
  `e^{4A_0Λ/Q}` is at most the constant `e^{4A_0/c}` (this is where `Q ≍ Λ` is used).
* `hit_rpow_le`: `h^ν ≤ (h + f)^ν` (the hit factor `h_i^ν` against the (H1) normalizer).
* `rare_div_floor`, `rare_all_indices`: `e^{−νA′Λ}/f^ν = e^{−ν(A′−A_0)Λ}` and, for `Q ≥ 8`,
  `A′ ≥ A_0 + 4`, `n ≤ e^Λ`, `n e^{−ν(A′−A_0)Λ} ≤ e^{−Λ}` (the rare end pays the floor and
  all indices).
* `floor_combo_one`, `floor_combo_two`: the two floor combinations of the charge ledger.
* `EndKind`, `endKind` and its lemmas: the endpoint priority as a decision list; blockage
  wins over everything, a score stop wins over a simultaneous target hit (`endKind_tie`), and
  the kinds partition every row (`endKind_indicator_sum`).

Deviations: `L` and `Λ` are the same real variable here (the paper's `Λ = L + C_fix` only
enlarges it). The endpoint priority is a pure classification of four tests; that a blocked
end has zero response, and that the hit kind has probability `≤ h_i`, are facts about the
physical product that this file does not model.
-/

noncomputable section
open Real

namespace CriticalCounting.HardCore.D2.Ledger

/-! ## The exponent `ν = 2σ = 1 − 4/Q` -/

/-- `σ = 1/2 − 2/Q`, the numerical power of the ratio weights `h^σ`. -/
def sigma (Q : ℝ) : ℝ := 1/2 - 2/Q

/-- `ν = 1 − 4/Q`, the rare-event exponent. -/
def nu (Q : ℝ) : ℝ := 1 - 4/Q

theorem nu_eq_two_sigma (Q : ℝ) : nu Q = 2 * sigma Q := by
  unfold nu sigma; ring

theorem half_le_nu {Q : ℝ} (hQ : 8 ≤ Q) : 1/2 ≤ nu Q := by
  unfold nu
  have hQ0 : 0 < Q := by linarith
  have : 4 / Q ≤ 1/2 := by rw [div_le_iff₀ hQ0]; linarith
  linarith

theorem nu_lt_one {Q : ℝ} (hQ : 0 < Q) : nu Q < 1 := by
  unfold nu
  have : 0 < 4 / Q := by positivity
  linarith

theorem nu_pos {Q : ℝ} (hQ : 8 ≤ Q) : 0 < nu Q := by
  linarith [half_le_nu hQ]

/-! ## The floor `f = e^{−A_0Λ}` -/

/-- The (H1) floor `h^fl_0 = e^{−A_0 Λ}`. -/
def floorW (A0 Λ : ℝ) : ℝ := exp (-(A0 * Λ))

theorem floorW_pos (A0 Λ : ℝ) : 0 < floorW A0 Λ := exp_pos _

/-- `f^{ν−1} = e^{4A_0Λ/Q}`: the price of passing from normalized to ordinary terms. -/
theorem floorW_rpow_nu_sub_one (A0 Λ Q : ℝ) :
    floorW A0 Λ ^ (nu Q - 1) = exp (4 * A0 * Λ / Q) := by
  unfold floorW nu
  rw [← exp_mul]
  congr 1
  ring

/-- Normalized to ordinary: `(h + f)^ν ≤ f^{ν−1}(h + f) = e^{4A_0Λ/Q}(h + f)`
for every `h ≥ 0` and `Q > 0`. -/
theorem floor_rpow_le {h A0 Λ Q : ℝ} (hh : 0 ≤ h) (hQ : 0 < Q) :
    (h + floorW A0 Λ) ^ nu Q ≤ exp (4 * A0 * Λ / Q) * (h + floorW A0 Λ) := by
  have hf := floorW_pos A0 Λ
  have hpos : 0 < h + floorW A0 Λ := by linarith
  have hsplit : (h + floorW A0 Λ) ^ nu Q =
      (h + floorW A0 Λ) ^ (nu Q - 1) * (h + floorW A0 Λ) := by
    rw [← rpow_add_one hpos.ne']
    ring_nf
  rw [hsplit, ← floorW_rpow_nu_sub_one A0 Λ Q]
  apply mul_le_mul_of_nonneg_right _ hpos.le
  exact rpow_le_rpow_of_nonpos hf (by linarith) (by linarith [nu_lt_one hQ])

/-- With `Q ≍ Λ` (here only `cΛ ≤ Q` is needed) the conversion factor is a constant. -/
theorem conv_le_const {A0 Λ Q c : ℝ} (hc : 0 < c) (hA0 : 0 ≤ A0)
    (hQ : c * Λ ≤ Q) (hQ0 : 0 < Q) :
    exp (4 * A0 * Λ / Q) ≤ exp (4 * A0 / c) := by
  apply exp_le_exp.mpr
  rw [div_le_div_iff₀ hQ0 hc]
  have h4 : 0 ≤ 4 * A0 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hQ h4]

/-- The hit factor of the Cauchy step never exceeds the (H1) normalizer. -/
theorem hit_rpow_le {h A0 Λ Q : ℝ} (hh : 0 ≤ h) (hQ : 8 ≤ Q) :
    h ^ nu Q ≤ (h + floorW A0 Λ) ^ nu Q :=
  rpow_le_rpow hh (by linarith [floorW_pos A0 Λ]) (nu_pos hQ).le

/-- The rare end divided by the floor: `e^{−νA′Λ} / f^ν = e^{−ν(A′−A_0)Λ}`. -/
theorem rare_div_floor (A0 A' Λ ν : ℝ) :
    exp (-(ν * (A' * Λ))) / floorW A0 Λ ^ ν = exp (-(ν * ((A' - A0) * Λ))) := by
  unfold floorW
  rw [← exp_mul, ← exp_sub]
  congr 1
  ring

/-- The rare end pays the floor and all `n ≤ e^Λ` indices once `A′ ≥ A_0 + 4`, `Q ≥ 8`. -/
theorem rare_all_indices {A0 A' Λ Q n : ℝ} (hQ : 8 ≤ Q) (hA : A0 + 4 ≤ A') (hΛ : 0 ≤ Λ)
    (hn : n ≤ exp Λ) :
    n * exp (-(nu Q * ((A' - A0) * Λ))) ≤ exp (-Λ) := by
  have hν := half_le_nu hQ
  have hexp : nu Q * ((A' - A0) * Λ) ≥ 2 * Λ := by
    have h1 : (A' - A0) * Λ ≥ 4 * Λ := by nlinarith
    nlinarith
  calc n * exp (-(nu Q * ((A' - A0) * Λ))) ≤ exp Λ * exp (-(2 * Λ)) := by
        apply mul_le_mul hn (exp_le_exp.mpr (by linarith)) (exp_pos _).le (exp_pos _).le
    _ = exp (-Λ) := by rw [← exp_add]; congr 1; ring

/-! ## The two floor combinations of the charge ledger -/

private lemma scaled_le_one {n L : ℝ} (hn : n ≤ exp L) :
    n * exp (-L) ≤ 1 := by
  calc n * exp (-L) ≤ exp L * exp (-L) := mul_le_mul_of_nonneg_right hn (exp_pos _).le
    _ = 1 := by rw [← exp_add]; simp

private lemma exp_le_pow {A L : ℝ} (k : ℕ) (hA : (k : ℝ) ≤ A) (hL : 0 ≤ L) :
    exp (-(A * L)) ≤ exp (-L) ^ k := by
  rw [← exp_nat_mul]
  apply exp_le_exp.mpr
  nlinarith

/-- `n f_* ≤ 2κ` where `f_* = κ n f + n β_tr`, `f = e^{−A_0L}`, `β_tr ≤ κ n e^{−A_bL}`,
for `A_0 ≥ 2`, `A_b ≥ 3`, `0 ≤ n ≤ e^L`. -/
theorem floor_combo_one {κ n L A0 Ab βtr : ℝ} (hκ : 0 ≤ κ) (hn0 : 0 ≤ n)
    (hn : n ≤ exp L) (hL : 0 ≤ L) (hA0 : 2 ≤ A0) (hAb : 3 ≤ Ab)
    (hβ : βtr ≤ κ * n * exp (-(Ab * L))) :
    n * (κ * n * exp (-(A0 * L)) + n * βtr) ≤ 2 * κ := by
  set x := n * exp (-L) with hx
  have hx0 : 0 ≤ x := mul_nonneg hn0 (exp_pos _).le
  have hx1 : x ≤ 1 := scaled_le_one hn
  have h2 := exp_le_pow 2 (by norm_num; linarith) hL (A := A0)
  have h3 := exp_le_pow 3 (by norm_num; linarith) hL (A := Ab)
  have e2 : n * (κ * n * exp (-(A0 * L))) ≤ κ * x ^ 2 := by
    have : n * (κ * n * exp (-L) ^ 2) = κ * x ^ 2 := by rw [hx]; ring
    rw [← this]
    apply mul_le_mul_of_nonneg_left _ hn0
    exact mul_le_mul_of_nonneg_left h2 (mul_nonneg hκ hn0)
  have e3 : n * (n * βtr) ≤ κ * x ^ 3 := by
    have : n * (n * (κ * n * exp (-L) ^ 3)) = κ * x ^ 3 := by rw [hx]; ring
    rw [← this]
    apply mul_le_mul_of_nonneg_left _ hn0
    apply mul_le_mul_of_nonneg_left _ hn0
    exact hβ.trans (mul_le_mul_of_nonneg_left h3 (mul_nonneg hκ hn0))
  have hx2 : x ^ 2 ≤ 1 := pow_le_one₀ hx0 hx1
  have hx3 : x ^ 3 ≤ 1 := pow_le_one₀ hx0 hx1
  nlinarith [mul_le_mul_of_nonneg_left hx2 hκ, mul_le_mul_of_nonneg_left hx3 hκ]

/-- `κ n β_tr + κ² n² f ≤ 2κ²` under the same hypotheses. -/
theorem floor_combo_two {κ n L A0 Ab βtr : ℝ} (hκ : 0 ≤ κ) (hn0 : 0 ≤ n)
    (hn : n ≤ exp L) (hL : 0 ≤ L) (hA0 : 2 ≤ A0) (hAb : 3 ≤ Ab)
    (hβ : βtr ≤ κ * n * exp (-(Ab * L))) :
    κ * n * βtr + κ ^ 2 * n ^ 2 * exp (-(A0 * L)) ≤ 2 * κ ^ 2 := by
  set x := n * exp (-L) with hx
  have hx0 : 0 ≤ x := mul_nonneg hn0 (exp_pos _).le
  have hx1 : x ≤ 1 := scaled_le_one hn
  have h2 := exp_le_pow 2 (by norm_num; linarith) hL (A := A0)
  have h3 := exp_le_pow 3 (by norm_num; linarith) hL (A := Ab)
  have hk2 : 0 ≤ κ ^ 2 := sq_nonneg κ
  have e1 : κ * n * βtr ≤ κ ^ 2 * x ^ 2 * exp (-L) := by
    have : κ * n * (κ * n * exp (-L) ^ 3) = κ ^ 2 * x ^ 2 * exp (-L) := by rw [hx]; ring
    rw [← this]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hκ hn0)
    exact hβ.trans (mul_le_mul_of_nonneg_left h3 (mul_nonneg hκ hn0))
  have e2 : κ ^ 2 * n ^ 2 * exp (-(A0 * L)) ≤ κ ^ 2 * x ^ 2 := by
    have : κ ^ 2 * n ^ 2 * exp (-L) ^ 2 = κ ^ 2 * x ^ 2 := by rw [hx]; ring
    rw [← this]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hx2 : x ^ 2 ≤ 1 := pow_le_one₀ hx0 hx1
  have hel : exp (-L) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hA : κ ^ 2 * x ^ 2 ≤ κ ^ 2 := by
    simpa using mul_le_mul_of_nonneg_left hx2 hk2
  have hB : κ ^ 2 * x ^ 2 * exp (-L) ≤ κ ^ 2 := by
    calc κ ^ 2 * x ^ 2 * exp (-L) ≤ κ ^ 2 * x ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hel (by positivity)
      _ ≤ κ ^ 2 := by simpa using hA
  linarith

/-! ## Endpoint priority -/

/-- The four endpoint kinds of an actual target tree, plus a running row. -/
inductive EndKind
  | blocked | score | hit | exhausted | running
  deriving DecidableEq

/-- Priority: (i) deterministic blockage, (ii) first artificial transport score stop,
(iii) target hit, (iv) genuine exhaustion. -/
def endKind (blocked score hit exhausted : Prop)
    [Decidable blocked] [Decidable score] [Decidable hit] [Decidable exhausted] : EndKind :=
  if blocked then .blocked
  else if score then .score
  else if hit then .hit
  else if exhausted then .exhausted
  else .running

section Priority
variable (bl sc ht ex : Prop) [Decidable bl] [Decidable sc] [Decidable ht] [Decidable ex]

theorem endKind_blocked (h : bl) : endKind bl sc ht ex = .blocked := by
  simp [endKind, h]

/-- A score–target tie belongs to the residual (score) event. -/
theorem endKind_tie (hb : ¬bl) (hs : sc) : endKind bl sc ht ex = .score := by
  simp [endKind, hb, hs]

theorem endKind_hit_iff : endKind bl sc ht ex = .hit ↔ ¬bl ∧ ¬sc ∧ ht := by
  unfold endKind
  by_cases hb : bl <;> by_cases hs : sc <;> by_cases hh : ht <;> by_cases he : ex <;>
    simp [hb, hs, hh, he]

theorem endKind_score_iff : endKind bl sc ht ex = .score ↔ ¬bl ∧ sc := by
  unfold endKind
  by_cases hb : bl <;> by_cases hs : sc <;> simp [hb, hs]
  split_ifs <;> simp

theorem endKind_exhausted_iff :
    endKind bl sc ht ex = .exhausted ↔ ¬bl ∧ ¬sc ∧ ¬ht ∧ ex := by
  unfold endKind
  by_cases hb : bl <;> by_cases hs : sc <;> by_cases hh : ht <;> by_cases he : ex <;>
    simp [hb, hs, hh, he]

theorem endKind_running_iff :
    endKind bl sc ht ex = .running ↔ ¬bl ∧ ¬sc ∧ ¬ht ∧ ¬ex := by
  unfold endKind
  by_cases hb : bl <;> by_cases hs : sc <;> by_cases hh : ht <;> by_cases he : ex <;>
    simp [hb, hs, hh, he]

/-- The hit kind lies inside the hit event (so its probability is at most that of a hit). -/
theorem hit_of_endKind (h : endKind bl sc ht ex = .hit) : ht :=
  ((endKind_hit_iff bl sc ht ex).1 h).2.2

/-- Every row has exactly one kind: the indicators of the five kinds sum to one. -/
theorem endKind_indicator_sum :
    ((if endKind bl sc ht ex = .blocked then 1 else 0) +
      (if endKind bl sc ht ex = .score then 1 else 0) +
      (if endKind bl sc ht ex = .hit then 1 else 0) +
      (if endKind bl sc ht ex = .exhausted then 1 else 0) +
      (if endKind bl sc ht ex = .running then 1 else 0) : ℝ) = 1 := by
  cases h : endKind bl sc ht ex <;> simp

end Priority

end CriticalCounting.HardCore.D2.Ledger
