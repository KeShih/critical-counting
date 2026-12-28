import CritFPTAS.WordsRate

/-!
# APPROXHYP node RD10 (PARAMS): the readout's numerical parameters, in the order of V3 §4

Design: `formalization/reports/APPROXHYP-design.md` §2.8 RD10, §4.1 items 3 and 12 (P2, P3).

Sources:

* `proof/readout.md:52`: "Fix `ϑ` strictly between `max(θ, d^{-1})` and `d^{-1/2}`."
* `proof/readout.md:57`: "For fixed `p₀ > 2` sufficiently close to two and `q < 1` sufficiently
  close to one we have `ϑ^{p₀}(d/q)^{p₀-1} < 1`."  (Here `q` is the reverse rate of (R17), written
  `κ`: design §4.1 item 3, P2.)
* `proof/readout.md:62`: "For the higher powers use (R20) and the probability to power `1-p` at
  moment `p`" — needs `ϑ^{p'}(d/κ)^{p'-1} < 1` for every `p' ∈ [2, p₀]` (V3 M6: log-linear in `p'`).
* `proof/readout.md:87–96` (R23): the `G`-exponent `-log d - (p-1) log κ + p ε'` must be negative,
  "choosing `ε'` small and `q` sufficiently close to one"; V3 M11 / design P3: **`p = 4a` is fixed
  before `κ`**.
* `proof/readout.md:104`: "Choose `ϑ` and `p₀ > 2` using just `θ, d`. Next choose the finite moment
  needed for `D` in §4. Make the static loss …, schedule parameter and reverse-proposal loss
  sufficiently small for these choices."
* `proof/readout.md:120`: "Choose `2 < p₁ < p₀`, then finite `a ≥ 2` with `1/p₁ + 2/a ≤ 1/2`. Use
  `p = 4a` in §2.2."
* `proof/readout.md:19–25` (R17): `c > 0` rational sufficiently small (design T1: the mass condition
  `c (d+1) κ ≤ d (1-κ)`, `AHRevTable.revMass_le_one`); (A2) with an exponent `a_{A2} > 0` and
  `κ e^{a_{A2}} < 1` (`AHRevTable.revTable_A2`).
* `proof/packets.md:15–25`: `B` an integer, "bounded for `B` large", "increasing `B` after fixing
  `c₁`" (`AHReqTable.reqTable_A2` needs `(d+2)² e^{a_{A2}} < B`; `reqMass_le_one` needs
  `B ≥ 2(d+2)`).
* V3 §4 (the audited order): `θ` → `ϑ, p₀, p₁, a, p = 4a` → `κ` → `c` → `a_{A2}` → `B` → `b` (R22)
  → `ε'`.  `ξ`, `t₀`, the block constants and the cutoffs come later and depend on analytic
  constants (`C_ε` of (R18), the (B26) rate, …) that are inputs of RD8/RD9, so they are not part of
  this purely numerical node.

## Statement (frozen)

* `readout_params` — existence of `ϑ, p₀, p₁, a_H (the Hölder `a`), κ ∈ ℚ, c ∈ ℚ, a_{A2}, B₀, b, ε₀`
  with every inequality listed above, the existential quantifiers nested in the audited order (so
  that, e.g., `κ` is chosen after `p = 4 a_H`).  The rate `θ = thetaW d` is the formal (W3) rate;
  its only input is `CritFPTAS.thetaW_mul_sqrt_lt_one` (reused, `WordsRate.lean`).

The conclusion is exactly the list of hypotheses that `AHRevTable.revMass_le_one`,
`AHRevTable.revTable_A2`, `AHReqTable.reqMass_le_one`, `AHReqTable.reqTable_A2` and the readout
table `AHReadTable.readTable_res` need.
-/

namespace CritFPTAS.AH

/-- **RD10 (PARAMS)** (`proof/readout.md:52, 57, 62, 87–96, 104, 120`; V3 §4; design §4.1 item 3):
for every `d ≥ 2` there are, in this order,
1. `ϑ ∈ (max(θ, 1/d), d^{-1/2})` with `θ = thetaW d`;
2. `2 < p₁ < p₀` with `ϑ^{p₀} d^{p₀-1} < 1`, and the Hölder exponent `a_H ≥ 2` with
   `1/p₁ + 2/a_H ≤ 1/2` (the moment `p = 4 a_H` of §2.2 is fixed here);
3. a rational reverse rate `κ ∈ (0,1)` with `ϑ^{p'}(d/κ)^{p'-1} < 1` for all `p' ∈ [2, p₀]`
   ((R20)–(R21)) and `(4a_H - 1)(-log κ) < log d` ((R23) at `p = 4a_H`);
4. a rational `c > 0` with the (R17) mass condition `c (d+1) κ ≤ d (1-κ)`;
5. an (A2) exponent `a > 0` with `κ e^a < 1`;
6. a threshold `B₀` such that every integer `B ≥ B₀` has `(d+2)² e^a < B` and `B ≥ 2(d+2)`;
7. the (R22) rate `b ∈ (0, -log θ)`;
8. a loss threshold `ε₀ > 0` such that every `ε' ∈ (0, ε₀]` has `ε' < b` and
   `(4a_H - 1)(-log κ) + 4 a_H ε' < log d` (both (R23) coefficients negative, V3 M11). -/
theorem readout_params {d : ℕ} (hd : 2 ≤ d) :
    ∃ ϑ p₀ p₁ aH : ℝ,
      max (thetaW d) (1 / (d : ℝ)) < ϑ ∧ ϑ < 1 / Real.sqrt d ∧
      2 < p₁ ∧ p₁ < p₀ ∧ ϑ ^ p₀ * (d : ℝ) ^ (p₀ - 1) < 1 ∧
      2 ≤ aH ∧ 1 / p₁ + 2 / aH ≤ 1 / 2 ∧
      ∃ κ : ℚ, 0 < κ ∧ κ < 1 ∧
        (∀ p' ∈ Set.Icc (2 : ℝ) p₀, ϑ ^ p' * ((d : ℝ) / κ) ^ (p' - 1) < 1) ∧
        (4 * aH - 1) * (-Real.log κ) < Real.log d ∧
        ∃ c : ℚ, 0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ) ∧
        ∃ a : ℝ, 0 < a ∧ (κ : ℝ) * Real.exp a < 1 ∧
        (∃ B₀ : ℕ, ∀ B : ℕ, B₀ ≤ B → ((d : ℝ) + 2) ^ 2 * Real.exp a < B ∧ 2 * (d + 2) ≤ B) ∧
        ∃ b : ℝ, 0 < b ∧ b < -Real.log (thetaW d) ∧
        ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε' : ℝ, 0 < ε' → ε' ≤ ε₀ →
          ε' < b ∧ (4 * aH - 1) * (-Real.log κ) + 4 * aH * ε' < Real.log d := by
  have hd0 : (0 : ℝ) < d := by have : (2 : ℝ) ≤ d := by exact_mod_cast hd
                               linarith
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hlogd : 0 < Real.log d := Real.log_pos (by linarith)
  set θ := thetaW d with hθ
  have hθ0 : 0 < θ := thetaW_pos hd
  have hθs : θ * Real.sqrt d < 1 := thetaW_mul_sqrt_lt_one hd
  have hsq0 : 0 < Real.sqrt d := Real.sqrt_pos.2 hd0
  have hsqd : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hd0.le
  have hsq1 : 1 < Real.sqrt d := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hθlt : θ < 1 / Real.sqrt d := by rw [lt_div_iff₀ hsq0]; exact hθs
  have hdlt : 1 / (d : ℝ) < 1 / Real.sqrt d := by
    rw [div_lt_div_iff₀ hd0 hsq0]
    nlinarith
  set m := max θ (1 / (d : ℝ)) with hm
  have hmlt : m < 1 / Real.sqrt d := max_lt hθlt hdlt
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) (le_max_right θ (1 / (d : ℝ)))
  set ϑ := (m + 1 / Real.sqrt d) / 2 with hϑ
  have hϑ1 : m < ϑ := by rw [hϑ]; linarith
  have hϑ2 : ϑ < 1 / Real.sqrt d := by rw [hϑ]; linarith
  have hϑ0 : 0 < ϑ := by linarith
  -- the slope `s = log ϑ + log d > 0` and the value at `p = 2`
  have hϑd : 1 < ϑ * d := by
    have : 1 / (d : ℝ) < ϑ := lt_of_le_of_lt (le_max_right θ _) hϑ1
    rw [div_lt_iff₀ hd0] at this
    linarith
  have hϑsq : ϑ * Real.sqrt d < 1 := by
    rw [lt_div_iff₀ hsq0] at hϑ2
    exact hϑ2
  have hϑ2d : ϑ ^ 2 * d < 1 := by
    have h0 : 0 ≤ ϑ * Real.sqrt d := by positivity
    have : (ϑ * Real.sqrt d) ^ 2 < 1 := by nlinarith
    calc ϑ ^ 2 * d = (ϑ * Real.sqrt d) ^ 2 := by rw [mul_pow, Real.sq_sqrt hd0.le]
      _ < 1 := this
  set sl := Real.log ϑ + Real.log d with hsl
  have hsl0 : 0 < sl := by
    rw [hsl, ← Real.log_mul hϑ0.ne' hd0.ne']
    exact Real.log_pos hϑd
  have hf2 : 2 * sl - Real.log d < 0 := by
    have : Real.log (ϑ ^ 2 * d) < 0 := Real.log_neg (by positivity) hϑ2d
    rw [Real.log_mul (by positivity) hd0.ne', Real.log_pow] at this
    rw [hsl]; push_cast at this; linarith
  set pst := Real.log d / sl with hpst
  have hpst2 : 2 < pst := by rw [hpst, lt_div_iff₀ hsl0]; linarith
  set p₀ := (2 + pst) / 2 with hp₀
  set p₁ := (2 + p₀) / 2 with hp₁
  have hp₀2 : 2 < p₀ := by rw [hp₀]; linarith
  have hp₀s : p₀ < pst := by rw [hp₀]; linarith
  have hp₁2 : 2 < p₁ := by rw [hp₁]; linarith
  have hp₁₀ : p₁ < p₀ := by rw [hp₁]; linarith
  set δ := Real.log d - p₀ * sl with hδ
  have hδ0 : 0 < δ := by
    rw [hδ]
    have : p₀ * sl < Real.log d := by
      have := (lt_div_iff₀ hsl0).1 hp₀s
      linarith
    linarith
  -- the exponent identity for `ϑ^p D^(p-1)`
  have hexpo : ∀ (p D : ℝ), 0 < D →
      ϑ ^ p * D ^ (p - 1) = Real.exp (p * Real.log ϑ + (p - 1) * Real.log D) := by
    intro p D hD
    rw [Real.rpow_def_of_pos hϑ0, Real.rpow_def_of_pos hD, ← Real.exp_add]
    ring_nf
  set aH := 4 * p₁ / (p₁ - 2) with haH
  have hp₁m : 0 < p₁ - 2 := by linarith
  have haH4 : 4 < aH := by
    rw [haH, lt_div_iff₀ hp₁m]; linarith
  have haH2 : 2 ≤ aH := by linarith
  have haHeq : 1 / p₁ + 2 / aH ≤ 1 / 2 := by
    rw [haH]
    have hp₁0 : 0 < p₁ := by linarith
    rw [div_add_div _ _ hp₁0.ne' (by positivity), div_le_div_iff₀ (by positivity) (by norm_num)]
    field_simp
    nlinarith
  have h4a : 0 < 4 * aH - 1 := by linarith
  set ℓm := min (δ / (p₀ - 1)) (Real.log d / (4 * aH - 1)) / 2 with hℓm
  have hp₀1 : 0 < p₀ - 1 := by linarith
  have hℓm0 : 0 < ℓm := by
    rw [hℓm]
    have := lt_min (div_pos hδ0 hp₀1) (div_pos hlogd h4a)
    linarith
  have hℓm1 : ℓm < δ / (p₀ - 1) := by
    rw [hℓm]
    have := min_le_left (δ / (p₀ - 1)) (Real.log d / (4 * aH - 1))
    have := div_pos hδ0 hp₀1
    linarith [min_le_left (δ / (p₀ - 1)) (Real.log d / (4 * aH - 1)),
      lt_min (div_pos hδ0 hp₀1) (div_pos hlogd h4a)]
  have hℓm2 : ℓm < Real.log d / (4 * aH - 1) := by
    rw [hℓm]
    linarith [min_le_right (δ / (p₀ - 1)) (Real.log d / (4 * aH - 1)),
      lt_min (div_pos hδ0 hp₀1) (div_pos hlogd h4a)]
  have hκ₀ : Real.exp (-ℓm) < 1 := by
    rw [Real.exp_lt_one_iff]; linarith
  obtain ⟨κ, hκ1, hκ2⟩ := exists_rat_btwn hκ₀
  have hκpos : (0 : ℝ) < κ := lt_trans (Real.exp_pos _) hκ1
  have hκpos' : (0 : ℚ) < κ := by exact_mod_cast hκpos
  have hκlt' : κ < (1 : ℚ) := by exact_mod_cast hκ2
  set ℓ := -Real.log κ with hℓ
  have hℓ0 : 0 < ℓ := by
    rw [hℓ, neg_pos]; exact Real.log_neg hκpos hκ2
  have hℓ1 : ℓ < ℓm := by
    rw [hℓ]
    have := Real.log_lt_log (Real.exp_pos _) hκ1
    rw [Real.log_exp] at this
    linarith
  have hκexp : (κ : ℝ) = Real.exp (-ℓ) := by
    rw [hℓ, neg_neg, Real.exp_log hκpos]
  have hR23 : (4 * aH - 1) * ℓ < Real.log d := by
    have := (lt_div_iff₀ h4a).1 (lt_trans hℓ1 hℓm2)
    linarith
  refine ⟨ϑ, p₀, p₁, aH, hϑ1, hϑ2, hp₁2, hp₁₀, ?_, haH2, haHeq, κ, hκpos',
    hκlt', ?_, hR23, ?_⟩
  · -- `ϑ^{p₀} d^{p₀-1} < 1`
    rw [hexpo p₀ d hd0, Real.exp_lt_one_iff]
    have : p₀ * Real.log ϑ + (p₀ - 1) * Real.log d = p₀ * sl - Real.log d := by rw [hsl]; ring
    rw [this]; linarith
  · -- (R20)–(R21) for every `p' ∈ [2, p₀]`
    intro p' hp'
    obtain ⟨hp'1, hp'2⟩ := hp'
    have hD : (0 : ℝ) < (d : ℝ) / κ := div_pos hd0 hκpos
    rw [hexpo p' _ hD, Real.exp_lt_one_iff, Real.log_div hd0.ne' hκpos.ne']
    have e : p' * Real.log ϑ + (p' - 1) * (Real.log d - Real.log κ) =
        (p' * sl - Real.log d) + (p' - 1) * ℓ := by rw [hsl, hℓ]; ring
    rw [e]
    have h1 : p' * sl - Real.log d ≤ -δ := by
      have := mul_le_mul_of_nonneg_right hp'2 hsl0.le
      have e2 : -δ = p₀ * sl - Real.log d := by rw [hδ]; ring
      rw [e2]; linarith
    have h2 : (p' - 1) * ℓ ≤ (p₀ - 1) * ℓ :=
      mul_le_mul_of_nonneg_right (by linarith) hℓ0.le
    have h3 : (p₀ - 1) * ℓ < δ := by
      have := (lt_div_iff₀ hp₀1).1 (lt_trans hℓ1 hℓm1)
      linarith
    linarith
  · -- `c`, `a`, `B₀`, `b`, `ε₀`
    have hκq1 : (0 : ℚ) < 1 - κ := by linarith
    refine ⟨(d : ℚ) * (1 - κ) / (((d : ℚ) + 1) * κ), by positivity, ?_, ℓ / 2, by linarith, ?_, ?_⟩
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      ring_nf
      exact le_rfl
    · rw [hκexp, ← Real.exp_add, Real.exp_lt_one_iff]; linarith
    · refine ⟨⟨⌈((d : ℝ) + 2) ^ 2 * Real.exp (ℓ / 2)⌉₊ + 1 + 2 * (d + 2),
        fun B hB => ⟨?_, by omega⟩⟩, ?_⟩
      · have h1 := Nat.le_ceil (((d : ℝ) + 2) ^ 2 * Real.exp (ℓ / 2))
        have h2 : ((⌈((d : ℝ) + 2) ^ 2 * Real.exp (ℓ / 2)⌉₊ + 1 + 2 * (d + 2) : ℕ) : ℝ) ≤ B := by
          exact_mod_cast hB
        push_cast at h2
        have : (0 : ℝ) ≤ 2 * ((d : ℝ) + 2) := by positivity
        linarith
      · have hθ1 : θ < 1 := by
          have : 1 / Real.sqrt d < 1 := by rw [div_lt_one hsq0]; exact hsq1
          linarith
        have hlθ : 0 < -Real.log θ := by rw [neg_pos]; exact Real.log_neg hθ0 hθ1
        refine ⟨-Real.log θ / 2, by linarith, by linarith, ?_⟩
        have hgap : 0 < Real.log d - (4 * aH - 1) * ℓ := by linarith
        refine ⟨min (-Real.log θ / 4) ((Real.log d - (4 * aH - 1) * ℓ) / (8 * aH)),
          lt_min (by linarith) (by positivity), fun ε' hε'0 hε'1 => ⟨?_, ?_⟩⟩
        · have := min_le_left (-Real.log θ / 4) ((Real.log d - (4 * aH - 1) * ℓ) / (8 * aH))
          linarith
        · have h1 := min_le_right (-Real.log θ / 4) ((Real.log d - (4 * aH - 1) * ℓ) / (8 * aH))
          have h2 : ε' ≤ (Real.log d - (4 * aH - 1) * ℓ) / (8 * aH) := le_trans hε'1 h1
          rw [le_div_iff₀ (by positivity)] at h2
          linarith

end CritFPTAS.AH
