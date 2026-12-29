import CritFPTAS.SCHeatN_h4b

/-!
# SC-HEAT node `h4b_sharp` — proof (node file)

Obligation `scheat`; design log `formalization/reports/SCHEAT-design.md` (§14 the v3 split of
`h2u`, §15.h4b_sharp this proof). This file proves the frozen statement
`CritFPTAS.SCHeat.h4b_sharp` of `SCHeatNodes2.lean` (frozen v3, sha256 `a7947e2c…2c1f`; restated
verbatim below as `CritFPTAS.SCHeat.N.h4b_sharp`, with the alias
`CritFPTAS.SCHeat.h4b_sharp_proof`) from four of its six `may_assume` entries, `cfg_split`, `h3`,
`h4a`, `c5_msg`, taken as the explicit hypotheses `H_cfg_split`, `H_h3`, `H_h4a`, `H_c5_msg`
(verbatim the frozen statements of `SCHeatNodes.lean`, at `α : Type`, the universe at which
`h4b_sharp` uses them; the same four hypothesis types as the round-1 `N.h4b`). `tree_rec` and `h4b`
are not needed. It imports the sorry-free round-1 node file `SCHeatN_h4b` only, never
`SCHeatNodes` or `SCHeatNodes2`.

C-3 §3, proof of Lemma B: "By (H4), `E|H_u−1|≤√V_u`. The variance recursion
`V_v/p_v≤(1+K sup|H−1|)d^{−1}max V_i/p_i` holds on noninitial rows by (C5). With
`sup|H−1|≤C(1+h)^{−1/2}`, this gives `e_t≤Cε_{l−t}` uniformly over trees", with
"`ε_h:=e^{C√h}d^{−h/2}`". heat.md (H4): "by (H3) the variance equals `p_v²E_⊗[H_v(∏_iH_i−1)²]`.
Divide by `p_v` and use the first bound and independence. As `h→∞` the result is bounded by
`(1+o(1))Σ_ip_vp_i max_iE(H_i−1)²/p_i`. By (C5) the sum of `p_vp_i` is at most `1/d` on noninitial
rows."

## Proof

Write `V_u = E_u(H_u−1)²` (`N.h4b_V`, definitionally the quantity of the statement), `p_u` the
message, `h = l − |u|`, `C₄` the constant of `h4a`.

* **One step** (`gstep`). At a free `u` of height `n+1` whose children satisfy
  `V_{ui} ≤ p_{ui}B` (`B ≥ 0`): `N.h4b_step` gives `V_u ≤ p_u²M(∏ᵢ(1+V_{ui})−1)` with
  `M = 1 + C₄/√(n+2) ≤ e^{C₄/√(n+1)}` (`h4a`). With `s = ΣᵢV_{ui}`: `∏(1+V)−1 ≤ se^s`
  (`h4b_sharp_prod_sub_one`: `∏(1+x) ≤ e^{Σx}`, `e^s−1 ≤ se^s`), `s ≤ BΣᵢp_{ui}` and
  `s ≤ (d+1)C₄²/(n+1) ≤ (d+1)C₄²/√(n+1)` (`h4a` at the children). Hence
  `V_u ≤ p_u·(p_uΣᵢp_{ui})·e^{K/√(n+1)}B`, `K = C₄ + (d+1)C₄²`.
* **Rows.** `c5_msg` at `b = 2` gives `p_uΣᵢp_{ui} ≤ 1/d` for `u ≠ []` (`hrow`, as in `N.h4b`);
  the root row is `≤ d+1` (`p ≤ 1`, at most `d+1` slots).
* **Iteration over the height** (`key`, no lower bound on `p` needed): for `n ≥ 0`, a free `u` of
  height `n+1` with `u ≠ []` or `n = 0` satisfies `V_u ≤ p_u B_n`,
  `B_n = B₀ d^{−n} exp(K Σ_{j<n+1}(j+1)^{−1/2})`. Base `n = 0`: the crude bound `V_u ≤ p_uB₀`,
  `B₀ = (1+C₄)((1+C₄²)^{d+1}−1)` (as in `N.h4b`). Step: `gstep` with the noninitial row, since
  `B_{n+1} = d⁻¹e^{K/√(n+2)}B_n`. Non-free children have `V = 0`.
* **Sum of square roots.** `SCRP.sum_inv_sqrt_le`: `Σ_{j<h}(j+1)^{−1/2} ≤ 2√h`, so
  `B_n ≤ B₀ d·d^{−(n+1)}e^{2K√(n+1)}`.
* **Assembly.** `h = 0`: `V ≤ C₄²` (`h4a`). `h ≥ 1`, `v ≠ []` or `h = 1`: `V_v ≤ p_vB_{h−1}`.
  Root at `h ≥ 2`: one initial row, `V ≤ (d+1)e^{K/√h}B_{h−2} = (d+1)d·B_{h−1}`.
  Constant `C = C₄² + 2K + (d+1)d²B₀`, chosen after `d, λ₋` only (P16).

Reused: `N.h4b_step`, `N.h4b_V`, `N.h4b_V_nonneg`, `N.h4b_V_not_mem`, `N.h4b_one_le_prod`,
`N.h4b_prod_crude`, `N.h4b_occ_nonneg`, `N.h4b_occ_le_one`, `N.h4b_hcE_le_const`,
`N.h4b_sub_nonneg`, `N.h4b_lev_sub`, `N.h4b_cfg_sub` (`SCHeatN_h4b`), and the four local
arguments `hVle`, `hMb`, `hrow`, `crude` of the round-1 `N.h4b` (copied, since they are `have`s
there); `SCRP.sum_inv_sqrt_le`; Mathlib `Real.add_one_le_exp`, `Real.exp_sum`, `Real.exp_add`,
`Real.exp_le_exp`, `Real.one_le_exp`, `Real.sqrt_le_sqrt`, `Real.sqrt_sq`,
`Finset.sum_range_succ`, `Finset.prod_le_prod₀`, `div_le_div_of_nonneg_left`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCHeat.N

open CritFPTAS CritFPTAS.SCAng CritFPTAS.SCRP CritFPTAS.SCAn.Poisson

/-- `∏(1+xᵢ) − 1 ≤ (Σxᵢ)·e^{Σxᵢ}` for `xᵢ ≥ 0` ("`(1+o(1))Σ`" in quantitative form). -/
lemma h4b_sharp_prod_sub_one {ι : Type*} (s : Finset ι) (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∏ i ∈ s, (1 + x i) - 1 ≤ (∑ i ∈ s, x i) * Real.exp (∑ i ∈ s, x i) := by
  have h1 : ∏ i ∈ s, (1 + x i) ≤ Real.exp (∑ i ∈ s, x i) := by
    rw [Real.exp_sum]
    exact prod_le_prod₀ (fun i _ => by linarith [hx i])
      (fun i _ => by linarith [Real.add_one_le_exp (x i)])
  have h2 : Real.exp (∑ i ∈ s, x i) - 1 ≤ (∑ i ∈ s, x i) * Real.exp (∑ i ∈ s, x i) := by
    have h := Real.add_one_le_exp (-∑ i ∈ s, x i)
    have he : Real.exp (-∑ i ∈ s, x i) * Real.exp (∑ i ∈ s, x i) = 1 := by
      rw [← Real.exp_add]; simp
    have := mul_le_mul_of_nonneg_right h (Real.exp_pos (∑ i ∈ s, x i)).le
    rw [he] at this
    nlinarith
  linarith

/-- **(H4) second bound with the sharp rate** (node `h4b_sharp`; verbatim restatement of the frozen
v3 statement), from the frozen statements `cfg_split`, `h3`, `h4a`, `c5_msg` (hypotheses
`H_cfg_split`, `H_h3`, `H_h4a`, `H_c5_msg`, at `α : Type`, in `may_assume` order). C-3 §3, proof of
Lemma B: "The variance recursion `V_v/p_v≤(1+K sup|H−1|)d^{−1}max V_i/p_i` holds on noninitial rows
by (C5). With `sup|H−1|≤C(1+h)^{−1/2}`, this gives `e_t≤Cε_{l−t}` uniformly over trees", with
"`ε_h:=e^{C√h}d^{−h/2}`". heat.md (H4): "By (C5) the sum of `p_vp_i` is at most `1/d` on noninitial
rows." Under the descendant law of `v` (predecessor vacant), `h = l − |v|`. -/
theorem h4b_sharp
    (H_cfg_split : ∀ {α : Type} [Fintype α] [DecidableEq α] (S : Finset (List α))
      (lam : List α → ℝ) (v : List α) (F : Finset (List α) → Finset (List α) → ℝ),
      ∑ I : Cfg S, wt S lam I * F (I.1 \ subtree S v) (I.1 ∩ subtree S v) =
        ∑ I : Cfg (S \ subtree S v), wt (S \ subtree S v) lam I *
          (if v ≠ [] ∧ v.dropLast ∈ I.1 then
            ∑ J : Cfg ((subtree S v).erase v), wt ((subtree S v).erase v) lam J * F I.1 J.1
          else ∑ J : Cfg (subtree S v), wt (subtree S v) lam J * F I.1 J.1))
    (H_h3 : ∀ {α : Type} [Fintype α] [DecidableEq α] (S : Finset (List α))
      (lam : List α → ℝ), (∀ v ∈ S, 0 ≤ lam v) → ∀ (l : ℕ) (β : Finset (List α)),
      β ⊆ level S l → ∀ (v : List α), v ∈ S → v.length < l →
      Hrat S lam l β v =
        1 / (1 - occMsg S lam v + occMsg S lam v * ∏ i, Hrat S lam l β (v ++ [i])))
    (H_h4a : ∀ {d : ℕ}, 2 ≤ d → ∀ {lamLo : ℝ}, 0 < lamLo →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α))
        (lam : List α → ℝ), HeatTree d lamLo S lam → ∀ (l : ℕ) (β : Finset (List α)),
          β ⊆ level S l → ∀ v ∈ S, v.length ≤ l →
            |Hrat S lam l β v - 1| ≤ C / Real.sqrt (1 + ((l - v.length : ℕ) : ℝ)))
    (H_c5_msg : ∀ {d : ℕ}, 2 ≤ d → ∀ {lamLo : ℝ}, 0 < lamLo →
      ∃ ρ : ℝ, 2 < ρ ∧ ∀ b : ℝ, 0 < b → b ≤ ρ →
        ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ),
          HeatTree d lamLo S lam →
            (∀ v : List α, v ≠ [] → (d : ℝ)⁻¹ * ∑ i, ((d : ℝ) * msgRow S lam v i) ^ b ≤ 1) ∧
            ((d : ℝ)⁻¹ * ∑ i, ((d : ℝ) * msgRow S lam [] i) ^ b ≤
              ((d : ℝ) + 1) * (d : ℝ) ^ b))
    {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α))
      (lam : List α → ℝ), HeatTree d lamLo S lam → ∀ (l : ℕ), ∀ v ∈ S, v.length ≤ l →
        hcE (subtree S v) lam (fun J => (Hrat S lam l (lev l J) v - 1) ^ 2) ≤
          C * Real.exp (C * Real.sqrt ((l - v.length : ℕ) : ℝ)) * ((d : ℝ)⁻¹) ^ (l - v.length) := by
  obtain ⟨Ca, hCa, HCa⟩ := H_h4a hd hlo
  obtain ⟨ρ, hρ, H5⟩ := H_c5_msg hd hlo
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  obtain ⟨B₀, hB₀def⟩ : ∃ B₀ : ℝ, B₀ = (1 + Ca) * ((1 + Ca ^ 2) ^ (d + 1) - 1) := ⟨_, rfl⟩
  have hB₀ : 0 ≤ B₀ := by
    have : (1 : ℝ) ≤ (1 + Ca ^ 2) ^ (d + 1) := one_le_pow₀ (by nlinarith)
    rw [hB₀def]
    exact mul_nonneg (by linarith) (by linarith)
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = Ca + ((d : ℝ) + 1) * Ca ^ 2 := ⟨_, rfl⟩
  have hK : 0 ≤ K := by rw [hKdef]; positivity
  -- the height profile `B_n = B₀ d^{-n} exp(K Σ_{j<n+1} (j+1)^{-1/2})`
  obtain ⟨Bn, hBn⟩ : ∃ Bn : ℕ → ℝ, ∀ n, Bn n = B₀ * ((d : ℝ)⁻¹) ^ n *
      Real.exp (K * ∑ j ∈ range (n + 1), 1 / Real.sqrt ((j : ℝ) + 1)) := ⟨_, fun _ => rfl⟩
  have hBn0 : ∀ n, 0 ≤ Bn n := fun n => by
    rw [hBn]
    exact mul_nonneg (mul_nonneg hB₀ (by positivity)) (Real.exp_pos _).le
  have hBn_one : B₀ ≤ Bn 0 := by
    rw [hBn, pow_zero, mul_one]
    have : 0 ≤ K * ∑ j ∈ range (0 + 1), 1 / Real.sqrt ((j : ℝ) + 1) :=
      mul_nonneg hK (sum_nonneg fun j _ => by positivity)
    calc B₀ = B₀ * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.one_le_exp this) hB₀
  have hBn_succ : ∀ n : ℕ, Bn (n + 1) =
      (d : ℝ)⁻¹ * Real.exp (K / Real.sqrt (((n + 1 : ℕ) : ℝ) + 1)) * Bn n := by
    intro n
    rw [hBn (n + 1), hBn n, sum_range_succ _ (n + 1), mul_add, Real.exp_add, pow_succ,
      mul_one_div]
    ring
  have hBn_le : ∀ n : ℕ, Bn n ≤
      B₀ * d * ((d : ℝ)⁻¹) ^ (n + 1) * Real.exp (2 * K * Real.sqrt ((n + 1 : ℕ) : ℝ)) := by
    intro n
    have hs := sum_inv_sqrt_le (n + 1)
    have e : B₀ * d * ((d : ℝ)⁻¹) ^ (n + 1) = B₀ * ((d : ℝ)⁻¹) ^ n := by
      calc B₀ * d * ((d : ℝ)⁻¹) ^ (n + 1) = B₀ * ((d : ℝ)⁻¹) ^ n * (d * (d : ℝ)⁻¹) := by
            rw [pow_succ]; ring
        _ = _ := by rw [mul_inv_cancel₀ hd0.ne', mul_one]
    rw [hBn, e]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hB₀ (by positivity))
    apply Real.exp_le_exp.2
    calc K * ∑ j ∈ range (n + 1), 1 / Real.sqrt ((j : ℝ) + 1)
        ≤ K * (2 * Real.sqrt ((n + 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hs hK
      _ = _ := by ring
  have hC0 : 0 ≤ Ca ^ 2 + 2 * K + ((d : ℝ) + 1) * (d : ℝ) ^ 2 * B₀ := by positivity
  refine ⟨Ca ^ 2 + 2 * K + ((d : ℝ) + 1) * (d : ℝ) ^ 2 * B₀, hC0, ?_⟩
  intro α _ _ S lam hT l v hv hvl
  have hlam : ∀ v ∈ S, 0 ≤ lam v := fun v hv => hlo.le.trans (hT.lam_lo v hv)
  have hcard : (Fintype.card α : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hT.card_le
  -- (H4), first bound, squared: `V_c ≤ C²/(1+h_c)` (as in `N.h4b`)
  have hVle : ∀ c : List α, c.length ≤ l →
      h4b_V S lam l c ≤ Ca ^ 2 / (1 + ((l - c.length : ℕ) : ℝ)) := by
    intro c hc
    by_cases hcS : c ∈ S
    · unfold h4b_V
      apply h4b_hcE_le_const (h4b_sub_nonneg hlam c)
      intro I
      have hβ : lev l I.1 ⊆ level S l := h4b_lev_sub ((h4b_cfg_sub I).trans (filter_subset _ _)) l
      have h := HCa α S lam hT l (lev l I.1) hβ c hcS hc
      have hx : (0 : ℝ) < 1 + ((l - c.length : ℕ) : ℝ) := by positivity
      calc (Hrat S lam l (lev l I.1) c - 1) ^ 2 = |Hrat S lam l (lev l I.1) c - 1| ^ 2 :=
            (sq_abs _).symm
        _ ≤ (Ca / Real.sqrt (1 + ((l - c.length : ℕ) : ℝ))) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) h 2
        _ = _ := by rw [div_pow, Real.sq_sqrt hx.le]
    · rw [h4b_V_not_mem S lam l hcS]
      positivity
  have hMb : ∀ u ∈ S, u.length ≤ l → ∀ β ⊆ level S l,
      Hrat S lam l β u ≤ 1 + Ca / Real.sqrt (1 + ((l - u.length : ℕ) : ℝ)) := by
    intro u hu hul β hβ
    have h := HCa α S lam hT l β hβ u hu hul
    linarith [le_abs_self (Hrat S lam l β u - 1)]
  -- (C5) at `b = 2`: `Σᵢ p_u p_{ui} ≤ 1/d` on noninitial rows (as in `N.h4b`)
  have hrow : ∀ u : List α, u ≠ [] →
      occMsg S lam u * ∑ i, occMsg S lam (u ++ [i]) ≤ (d : ℝ)⁻¹ := by
    intro u hu
    have h := (H5 2 two_pos hρ.le α S lam hT).1 u hu
    have e : ∀ i, ((d : ℝ) * msgRow S lam u i) ^ (2 : ℝ) =
        (d : ℝ) ^ 2 * (occMsg S lam u * occMsg S lam (u ++ [i])) := by
      intro i
      rw [Real.rpow_two, mul_pow, msgRow,
        Real.sq_sqrt (mul_nonneg (h4b_occ_nonneg hlam _) (h4b_occ_nonneg hlam _))]
    rw [sum_congr rfl fun i _ => e i, ← mul_sum, ← mul_sum] at h
    have e2 : (d : ℝ)⁻¹ * ((d : ℝ) ^ 2 * (occMsg S lam u * ∑ i, occMsg S lam (u ++ [i]))) =
        d * (occMsg S lam u * ∑ i, occMsg S lam (u ++ [i])) := by
      field_simp
    rw [e2] at h
    calc occMsg S lam u * ∑ i, occMsg S lam (u ++ [i])
        = (d * (occMsg S lam u * ∑ i, occMsg S lam (u ++ [i]))) * (d : ℝ)⁻¹ := by
          field_simp
      _ ≤ 1 * (d : ℝ)⁻¹ := by gcongr
      _ = (d : ℝ)⁻¹ := one_mul _
  -- the crude bound at the first row above the level (as in `N.h4b`)
  have crude : ∀ u ∈ S, u.length < l → h4b_V S lam l u ≤ occMsg S lam u * B₀ := by
    intro u hu hul
    have hstep := h4b_step lam (fun X c F => H_cfg_split X lam c F) S hlam l u hul
      (fun β hβ => H_h3 S lam hlam l β hβ u hu hul) _ (hMb u hu hul.le)
    have hVi : ∀ i, h4b_V S lam l (u ++ [i]) ≤ Ca ^ 2 := fun i =>
      (hVle _ (by simp; omega)).trans (div_le_self (sq_nonneg _) (by
        have : (0 : ℝ) ≤ ((l - (u ++ [i]).length : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith))
    have hP1 := h4b_one_le_prod univ (fun i => h4b_V S lam l (u ++ [i]))
      (fun i => h4b_V_nonneg hlam l _)
    have hP2 : ∏ i, (1 + h4b_V S lam l (u ++ [i])) ≤ (1 + Ca ^ 2) ^ (d + 1) := by
      refine (h4b_prod_crude univ _ _ (fun i => h4b_V_nonneg hlam l _) hVi).trans ?_
      rw [card_univ]
      exact pow_le_pow_right₀ (by nlinarith) hT.card_le
    have hsq1 : 1 ≤ Real.sqrt (1 + ((l - u.length : ℕ) : ℝ)) := by
      have := Nat.cast_nonneg (α := ℝ) (l - u.length)
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ _ := Real.sqrt_le_sqrt (by linarith)
    have hM1 : 0 ≤ Ca / Real.sqrt (1 + ((l - u.length : ℕ) : ℝ)) :=
      div_nonneg hCa (Real.sqrt_nonneg _)
    have hM2 : Ca / Real.sqrt (1 + ((l - u.length : ℕ) : ℝ)) ≤ Ca := div_le_self hCa hsq1
    have hp0 := h4b_occ_nonneg hlam u
    have hp1 := h4b_occ_le_one hlam u
    calc h4b_V S lam l u
        ≤ occMsg S lam u ^ 2 * (1 + Ca / Real.sqrt (1 + ((l - u.length : ℕ) : ℝ))) *
            (∏ i, (1 + h4b_V S lam l (u ++ [i])) - 1) := hstep
      _ ≤ occMsg S lam u * (1 + Ca) * ((1 + Ca ^ 2) ^ (d + 1) - 1) := by
          apply mul_le_mul _ (by linarith) (by linarith) (by positivity)
          apply mul_le_mul (by nlinarith) (by linarith) (by linarith) hp0
      _ = occMsg S lam u * B₀ := by rw [hB₀def]; ring
  -- one step of the sharp variance recursion
  have gstep : ∀ u ∈ S, ∀ n : ℕ, u.length + (n + 1) = l → ∀ Bc : ℝ, 0 ≤ Bc →
      (∀ i, h4b_V S lam l (u ++ [i]) ≤ occMsg S lam (u ++ [i]) * Bc) →
      h4b_V S lam l u ≤ occMsg S lam u * ((occMsg S lam u * ∑ i, occMsg S lam (u ++ [i])) *
        (Real.exp (K / Real.sqrt ((n : ℝ) + 1)) * Bc)) := by
    intro u hu n hn Bc hBc hch
    have hul : u.length < l := by omega
    have hstep := h4b_step lam (fun X c F => H_cfg_split X lam c F) S hlam l u hul
      (fun β hβ => H_h3 S lam hlam l β hβ u hu hul) _ (hMb u hu hul.le)
    have hlk : l - u.length = n + 1 := by omega
    have hsq : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have hM : 1 + Ca / Real.sqrt (1 + ((l - u.length : ℕ) : ℝ)) ≤
        Real.exp (Ca / Real.sqrt ((n : ℝ) + 1)) := by
      rw [hlk]
      have h1 : Ca / Real.sqrt (1 + ((n + 1 : ℕ) : ℝ)) ≤ Ca / Real.sqrt ((n : ℝ) + 1) := by
        apply div_le_div_of_nonneg_left hCa hsq
        apply Real.sqrt_le_sqrt
        push_cast
        linarith
      linarith [Real.add_one_le_exp (Ca / Real.sqrt ((n : ℝ) + 1))]
    have hVi : ∀ i, h4b_V S lam l (u ++ [i]) ≤ Ca ^ 2 / ((n : ℝ) + 1) := by
      intro i
      have := hVle (u ++ [i]) (by simp; omega)
      have e : l - (u ++ [i]).length = n := by simp; omega
      rw [e, add_comm (1 : ℝ)] at this
      exact this
    have hsqle : Real.sqrt ((n : ℝ) + 1) ≤ (n : ℝ) + 1 := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      calc Real.sqrt ((n : ℝ) + 1) ≤ Real.sqrt (((n : ℝ) + 1) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith)
        _ = (n : ℝ) + 1 := Real.sqrt_sq (by linarith)
    have hs0 : 0 ≤ ∑ i, h4b_V S lam l (u ++ [i]) := sum_nonneg fun i _ => h4b_V_nonneg hlam l _
    have hsle : ∑ i, h4b_V S lam l (u ++ [i]) ≤
        ((d : ℝ) + 1) * Ca ^ 2 / Real.sqrt ((n : ℝ) + 1) := by
      calc ∑ i, h4b_V S lam l (u ++ [i]) ≤ ∑ _i : α, Ca ^ 2 / ((n : ℝ) + 1) :=
            sum_le_sum fun i _ => hVi i
        _ = (Fintype.card α : ℝ) * (Ca ^ 2 / ((n : ℝ) + 1)) := by
            rw [sum_const, card_univ, nsmul_eq_mul]
        _ ≤ ((d : ℝ) + 1) * (Ca ^ 2 / Real.sqrt ((n : ℝ) + 1)) :=
            mul_le_mul hcard (div_le_div_of_nonneg_left (sq_nonneg _) hsq hsqle)
              (by positivity) (by positivity)
        _ = _ := by ring
    have hP0 : 0 ≤ ∑ i, occMsg S lam (u ++ [i]) := sum_nonneg fun i _ => h4b_occ_nonneg hlam _
    have hsB : ∑ i, h4b_V S lam l (u ++ [i]) ≤ Bc * ∑ i, occMsg S lam (u ++ [i]) := by
      rw [mul_sum]
      exact sum_le_sum fun i _ => by rw [mul_comm]; exact hch i
    have hprod : ∏ i, (1 + h4b_V S lam l (u ++ [i])) - 1 ≤
        (∑ i, h4b_V S lam l (u ++ [i])) * Real.exp (∑ i, h4b_V S lam l (u ++ [i])) :=
      h4b_sharp_prod_sub_one univ _ (fun i => h4b_V_nonneg hlam l _)
    have hP1 := h4b_one_le_prod univ (fun i => h4b_V S lam l (u ++ [i]))
      (fun i => h4b_V_nonneg hlam l _)
    have hKe : Real.exp (K / Real.sqrt ((n : ℝ) + 1)) = Real.exp (Ca / Real.sqrt ((n : ℝ) + 1)) *
        Real.exp (((d : ℝ) + 1) * Ca ^ 2 / Real.sqrt ((n : ℝ) + 1)) := by
      rw [← Real.exp_add, hKdef, add_div]
    calc h4b_V S lam l u
        ≤ occMsg S lam u ^ 2 * (1 + Ca / Real.sqrt (1 + ((l - u.length : ℕ) : ℝ))) *
            (∏ i, (1 + h4b_V S lam l (u ++ [i])) - 1) := hstep
      _ ≤ occMsg S lam u ^ 2 * Real.exp (Ca / Real.sqrt ((n : ℝ) + 1)) *
            ((∑ i, h4b_V S lam l (u ++ [i])) * Real.exp (∑ i, h4b_V S lam l (u ++ [i]))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hM (sq_nonneg _)) hprod (by linarith)
            (by positivity)
      _ ≤ occMsg S lam u ^ 2 * Real.exp (Ca / Real.sqrt ((n : ℝ) + 1)) *
            ((Bc * ∑ i, occMsg S lam (u ++ [i])) *
              Real.exp (((d : ℝ) + 1) * Ca ^ 2 / Real.sqrt ((n : ℝ) + 1))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul hsB (Real.exp_le_exp.2 hsle) (Real.exp_pos _).le (mul_nonneg hBc hP0)
      _ = _ := by rw [hKe]; ring
  -- the iteration over the height (noninitial rows, or the first row above the level)
  have key : ∀ n : ℕ, ∀ u ∈ S, (u ≠ [] ∨ n = 0) → u.length + (n + 1) = l →
      h4b_V S lam l u ≤ occMsg S lam u * Bn n := by
    intro n
    induction n with
    | zero =>
      intro u hu _ hul
      exact (crude u hu (by omega)).trans
        (mul_le_mul_of_nonneg_left hBn_one (h4b_occ_nonneg hlam u))
    | succ n ih =>
      intro u hu hu0 hul
      have hu0' : u ≠ [] := hu0.resolve_right (by omega)
      have hch : ∀ i, h4b_V S lam l (u ++ [i]) ≤ occMsg S lam (u ++ [i]) * Bn n := by
        intro i
        by_cases hci : u ++ [i] ∈ S
        · exact ih (u ++ [i]) hci (Or.inl (by simp)) (by simp; omega)
        · rw [h4b_V_not_mem S lam l hci]
          exact mul_nonneg (h4b_occ_nonneg hlam _) (hBn0 n)
      have hg := gstep u hu (n + 1) hul (Bn n) (hBn0 n) hch
      have hr := hrow u hu0'
      have hp0 := h4b_occ_nonneg hlam u
      rw [hBn_succ n]
      calc h4b_V S lam l u ≤ occMsg S lam u * ((occMsg S lam u * ∑ i, occMsg S lam (u ++ [i])) *
            (Real.exp (K / Real.sqrt (((n + 1 : ℕ) : ℝ) + 1)) * Bn n)) := hg
        _ ≤ occMsg S lam u * ((d : ℝ)⁻¹ *
            (Real.exp (K / Real.sqrt (((n + 1 : ℕ) : ℝ) + 1)) * Bn n)) := by
            apply mul_le_mul_of_nonneg_left _ hp0
            exact mul_le_mul_of_nonneg_right hr (mul_nonneg (Real.exp_pos _).le (hBn0 n))
        _ = _ := by ring
  -- assembly
  have h2K : 2 * K ≤ Ca ^ 2 + 2 * K + ((d : ℝ) + 1) * (d : ℝ) ^ 2 * B₀ := by
    have : 0 ≤ ((d : ℝ) + 1) * (d : ℝ) ^ 2 * B₀ := by positivity
    nlinarith [sq_nonneg Ca]
  have fin : ∀ X : ℝ, 0 ≤ X → X ≤ Ca ^ 2 + 2 * K + ((d : ℝ) + 1) * (d : ℝ) ^ 2 * B₀ →
      h4b_V S lam l v ≤ X * Real.exp (2 * K * Real.sqrt ((l - v.length : ℕ) : ℝ)) *
        ((d : ℝ)⁻¹) ^ (l - v.length) →
      h4b_V S lam l v ≤ (Ca ^ 2 + 2 * K + ((d : ℝ) + 1) * (d : ℝ) ^ 2 * B₀) *
        Real.exp ((Ca ^ 2 + 2 * K + ((d : ℝ) + 1) * (d : ℝ) ^ 2 * B₀) *
          Real.sqrt ((l - v.length : ℕ) : ℝ)) * ((d : ℝ)⁻¹) ^ (l - v.length) := by
    intro X hX hXC h
    refine h.trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul hXC (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h2K (Real.sqrt_nonneg _)))
      (Real.exp_pos _).le hC0
  have hdB : B₀ * d ≤ Ca ^ 2 + 2 * K + ((d : ℝ) + 1) * (d : ℝ) ^ 2 * B₀ := by
    have h1 : B₀ * d ≤ ((d : ℝ) + 1) * (d : ℝ) ^ 2 * B₀ := by
      have : (d : ℝ) ≤ ((d : ℝ) + 1) * (d : ℝ) ^ 2 := by nlinarith
      nlinarith
    nlinarith [sq_nonneg Ca]
  show h4b_V S lam l v ≤ _
  rcases Nat.eq_zero_or_pos (l - v.length) with h0 | hpos
  · -- `h = 0`: `V ≤ C₄²` (`h4a`)
    refine fin (Ca ^ 2) (sq_nonneg _) (by nlinarith) ?_
    have := hVle v hvl
    rw [h0] at this ⊢
    simp only [Nat.cast_zero, add_zero, div_one, Real.sqrt_zero, mul_zero, Real.exp_zero,
      pow_zero, mul_one] at this ⊢
    exact this
  · obtain ⟨n, hn⟩ : ∃ n, l - v.length = n + 1 := ⟨l - v.length - 1, by omega⟩
    by_cases hv0 : v ≠ [] ∨ n = 0
    · -- a noninitial vertex, or the first row above the level
      refine fin (B₀ * d) (mul_nonneg hB₀ hd0.le) hdB ?_
      have hk := key n v hv hv0 (by omega)
      have hp1 := h4b_occ_le_one hlam v
      rw [hn]
      calc h4b_V S lam l v ≤ occMsg S lam v * Bn n := hk
        _ ≤ Bn n := mul_le_of_le_one_left (hBn0 n) hp1
        _ ≤ _ := (hBn_le n).trans (le_of_eq (by ring))
    · -- the root at height `≥ 2`: one initial row
      have hn0 : n ≠ 0 := fun h => hv0 (Or.inr h)
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      refine fin (((d : ℝ) + 1) * (d : ℝ) ^ 2 * B₀) (by positivity)
        (by nlinarith [sq_nonneg Ca]) ?_
      have hch : ∀ i, h4b_V S lam l (v ++ [i]) ≤ occMsg S lam (v ++ [i]) * Bn m := by
        intro i
        by_cases hci : v ++ [i] ∈ S
        · exact key m (v ++ [i]) hci (Or.inl (by simp)) (by simp; omega)
        · rw [h4b_V_not_mem S lam l hci]
          exact mul_nonneg (h4b_occ_nonneg hlam _) (hBn0 m)
      have hg := gstep v hv (m + 1) (by omega) (Bn m) (hBn0 m) hch
      have hp0 := h4b_occ_nonneg hlam v
      have hp1 := h4b_occ_le_one hlam v
      have hsum : ∑ i, occMsg S lam (v ++ [i]) ≤ (d : ℝ) + 1 := by
        calc ∑ i, occMsg S lam (v ++ [i]) ≤ ∑ _i : α, (1 : ℝ) :=
              sum_le_sum fun i _ => h4b_occ_le_one hlam _
          _ = (Fintype.card α : ℝ) := by rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
          _ ≤ _ := hcard
      have hsum0 : 0 ≤ ∑ i, occMsg S lam (v ++ [i]) := sum_nonneg fun i _ => h4b_occ_nonneg hlam _
      have hE : 0 ≤ Real.exp (K / Real.sqrt (((m + 1 : ℕ) : ℝ) + 1)) * Bn m :=
        mul_nonneg (Real.exp_pos _).le (hBn0 m)
      have hrow0 : occMsg S lam v * ∑ i, occMsg S lam (v ++ [i]) ≤ (d : ℝ) + 1 := by
        calc occMsg S lam v * ∑ i, occMsg S lam (v ++ [i]) ≤ 1 * ((d : ℝ) + 1) :=
              mul_le_mul hp1 hsum hsum0 zero_le_one
          _ = _ := one_mul _
      have hS := hBn_succ m
      have hEq : Real.exp (K / Real.sqrt (((m + 1 : ℕ) : ℝ) + 1)) * Bn m = d * Bn (m + 1) := by
        rw [hS, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hd0.ne', one_mul]
      have hL := hBn_le (m + 1)
      rw [hn]
      calc h4b_V S lam l v
          ≤ occMsg S lam v * ((occMsg S lam v * ∑ i, occMsg S lam (v ++ [i])) *
            (Real.exp (K / Real.sqrt (((m + 1 : ℕ) : ℝ) + 1)) * Bn m)) := hg
        _ ≤ 1 * (((d : ℝ) + 1) * (Real.exp (K / Real.sqrt (((m + 1 : ℕ) : ℝ) + 1)) * Bn m)) :=
            mul_le_mul hp1 (mul_le_mul_of_nonneg_right hrow0 hE)
              (mul_nonneg (mul_nonneg hp0 hsum0) hE) zero_le_one
        _ = ((d : ℝ) + 1) * d * Bn (m + 1) := by rw [hEq]; ring
        _ ≤ ((d : ℝ) + 1) * d * (B₀ * d * ((d : ℝ)⁻¹) ^ (m + 1 + 1) *
              Real.exp (2 * K * Real.sqrt ((m + 1 + 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left hL (by positivity)
        _ = _ := by ring

end CritFPTAS.SCHeat.N

namespace CritFPTAS.SCHeat

open CritFPTAS CritFPTAS.SCAng CritFPTAS.SCRP CritFPTAS.SCAn.Poisson

/-- **(H4) second bound with the sharp rate**, the name requested by the proving workflow: the
same statement as `N.h4b_sharp` (the implication from the frozen `cfg_split`, `h3`, `h4a`,
`c5_msg` to the frozen `h4b_sharp`). -/
theorem h4b_sharp_proof
    (H_cfg_split : ∀ {α : Type} [Fintype α] [DecidableEq α] (S : Finset (List α))
      (lam : List α → ℝ) (v : List α) (F : Finset (List α) → Finset (List α) → ℝ),
      ∑ I : Cfg S, wt S lam I * F (I.1 \ subtree S v) (I.1 ∩ subtree S v) =
        ∑ I : Cfg (S \ subtree S v), wt (S \ subtree S v) lam I *
          (if v ≠ [] ∧ v.dropLast ∈ I.1 then
            ∑ J : Cfg ((subtree S v).erase v), wt ((subtree S v).erase v) lam J * F I.1 J.1
          else ∑ J : Cfg (subtree S v), wt (subtree S v) lam J * F I.1 J.1))
    (H_h3 : ∀ {α : Type} [Fintype α] [DecidableEq α] (S : Finset (List α))
      (lam : List α → ℝ), (∀ v ∈ S, 0 ≤ lam v) → ∀ (l : ℕ) (β : Finset (List α)),
      β ⊆ level S l → ∀ (v : List α), v ∈ S → v.length < l →
      Hrat S lam l β v =
        1 / (1 - occMsg S lam v + occMsg S lam v * ∏ i, Hrat S lam l β (v ++ [i])))
    (H_h4a : ∀ {d : ℕ}, 2 ≤ d → ∀ {lamLo : ℝ}, 0 < lamLo →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α))
        (lam : List α → ℝ), HeatTree d lamLo S lam → ∀ (l : ℕ) (β : Finset (List α)),
          β ⊆ level S l → ∀ v ∈ S, v.length ≤ l →
            |Hrat S lam l β v - 1| ≤ C / Real.sqrt (1 + ((l - v.length : ℕ) : ℝ)))
    (H_c5_msg : ∀ {d : ℕ}, 2 ≤ d → ∀ {lamLo : ℝ}, 0 < lamLo →
      ∃ ρ : ℝ, 2 < ρ ∧ ∀ b : ℝ, 0 < b → b ≤ ρ →
        ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ),
          HeatTree d lamLo S lam →
            (∀ v : List α, v ≠ [] → (d : ℝ)⁻¹ * ∑ i, ((d : ℝ) * msgRow S lam v i) ^ b ≤ 1) ∧
            ((d : ℝ)⁻¹ * ∑ i, ((d : ℝ) * msgRow S lam [] i) ^ b ≤
              ((d : ℝ) + 1) * (d : ℝ) ^ b))
    {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α))
      (lam : List α → ℝ), HeatTree d lamLo S lam → ∀ (l : ℕ), ∀ v ∈ S, v.length ≤ l →
        hcE (subtree S v) lam (fun J => (Hrat S lam l (lev l J) v - 1) ^ 2) ≤
          C * Real.exp (C * Real.sqrt ((l - v.length : ℕ) : ℝ)) * ((d : ℝ)⁻¹) ^ (l - v.length) :=
  N.h4b_sharp H_cfg_split H_h3 H_h4a H_c5_msg hd hlo

end CritFPTAS.SCHeat
