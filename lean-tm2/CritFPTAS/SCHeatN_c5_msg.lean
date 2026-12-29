import CritFPTAS.SCHeatDefs

/-!
# SC-HEAT node `c5_msg` — proof (node file)

Obligation `scheat`; design log `formalization/reports/SCHEAT-design.md` (§11.2 convention, §11.3
plan, row `c5_msg`). This file proves the frozen statement `CritFPTAS.SCHeat.c5_msg` of
`SCHeatNodes.lean` (restated verbatim below as `CritFPTAS.SCHeat.N.c5_msg`, and under the workflow
name `CritFPTAS.SCHeat.c5_msg_proof`) from its two `may_assume` entries, taken as explicit
hypotheses in `may_assume` order:

* `H_tree_rec` — verbatim the frozen statement of `tree_rec`, at universe `0` (`α : Type`), since
  `c5_msg` is stated for `α : Type`;
* `H_c5_alpha` — verbatim the frozen statement of `c5_alpha` (implicit binders written as
  `∀ {d : ℕ}, 2 ≤ d → ∀ {pbar : ℝ}, 0 ≤ pbar → pbar < 1 → …`).

It does **not** import `SCHeatNodes`.

heat.md (H6): "By (C5) the norm with counting measure on level `h` is consequently at most …";
(H12): "The powered sum for the chosen products follows from (C5)"; clocks.md (C5): "There exist
`p_*>2` … `E_i(e^{h min(t,1)} d√(pp_i))^{p_*}≤1`".

## Proof

* `c5_msg_occMsg_nonneg`, `c5_msg_occMsg_le_one`: every message is a Gibbs average of an indicator
  with nonnegative weights, so it lies in `[0, 1]`.
* `c5_msg_parOcc_le`: for `λ₀ ∈ [0, L]` and inputs in `[0, 1]`, `parOcc λ₀ p ≤ L/(1+L)`
  (`X = λ₀∏(1−pᵢ) ∈ [0, L]` and `x ↦ x/(1+x)` is increasing).
* With `p̄ := λ_c/(1+λ_c) ∈ [0, 1)`, `tree_rec` gives `p_u ≤ p̄` for every word `u` (a free site has
  `p_u = parOcc λ_u (…)` with `λ_u ∈ [λ₋, λ_c]`, a deleted site has `p_u = 0`).
* Take `s` from `c5_alpha` at `p̄` and `ρ := 2 + 2s > 2`.
* Noninitial row `v ≠ []`. If `v ∈ S`, `tree_rec` rewrites `msgRow S λ v i = √(parOcc λ_v p · pᵢ)`
  with `pᵢ = p_{v i}`; the nonzero `pᵢ` sit at free children (`tree_rec` again), of which there are
  at most `d` (`HeatTree.branch`), so `c5_alpha` applies verbatim. If `v ∉ S`, `p_v = 0`, every
  entry of the row is `√0 = 0` and `0^b = 0` (`b > 0`), so the row sum is `0 ≤ 1`.
* Root row (content-free): `msgRow ≤ 1`, so each term is at most `d^b` (`Real.rpow_le_rpow`), the
  sum is at most `card α · d^b ≤ (d+1)d^b` (`HeatTree.card_le`), and `d⁻¹ ≤ 1`.

Reused: `SCRP.parOcc` (definition), `SCAn.Poisson.hcWt`, `SCAn.Poisson.mem_indepSets_iff`,
`SCHeat.msgRow_nonneg` (`SCHeatDefs`), `CritFPTAS.lamc_pos`; the `[0,1]` bound follows the pattern
of `SCHeat.N.h3_occMsg_le_one` (`SCHeatN_h3.lean`, a parallel node file, not imported); Mathlib
`Real.rpow_le_rpow`, `Real.rpow_nonneg`, `Real.zero_rpow`, `Real.sqrt_le_one`, `Real.sqrt_zero`,
`mul_le_one₀`, `inv_le_one_of_one_le₀`, `Finset.prod_nonneg`, `Finset.prod_le_one₀`,
`div_le_one_of_le₀`, `div_le_div_iff₀`. No new definitions.
-/

noncomputable section

open Finset

namespace CritFPTAS.SCHeat.N

open CritFPTAS CritFPTAS.SCAng CritFPTAS.SCRP CritFPTAS.SCAn.Poisson

section Helpers

variable {α : Type} [Fintype α] [DecidableEq α]

/-- The hard-core weights on a subtree are nonnegative when the activities are. -/
lemma c5_msg_wt_nonneg (R : Finset (List α)) (lam : List α → ℝ) (hlam : ∀ v ∈ R, 0 ≤ lam v)
    (u : List α) (I : Cfg (subtree R u)) : 0 ≤ wt (subtree R u) lam I := by
  unfold wt hcWt
  exact prod_nonneg fun x hx =>
    hlam x (mem_filter.1 (((mem_indepSets_iff (treeG α)).1 I.2).1 hx)).1

/-- Every message is nonnegative when the activities are nonnegative on the free sites. -/
lemma c5_msg_occMsg_nonneg (R : Finset (List α)) (lam : List α → ℝ)
    (hlam : ∀ v ∈ R, 0 ≤ lam v) (u : List α) : 0 ≤ occMsg R lam u := by
  unfold occMsg marg hcE hcZ
  refine div_nonneg (sum_nonneg fun I _ => mul_nonneg (c5_msg_wt_nonneg R lam hlam u I) ?_)
    (sum_nonneg fun I _ => c5_msg_wt_nonneg R lam hlam u I)
  unfold ind
  split_ifs <;> norm_num

/-- Every message is at most one when the activities are nonnegative on the free sites. -/
lemma c5_msg_occMsg_le_one (R : Finset (List α)) (lam : List α → ℝ)
    (hlam : ∀ v ∈ R, 0 ≤ lam v) (u : List α) : occMsg R lam u ≤ 1 := by
  unfold occMsg marg hcE hcZ
  have hw := c5_msg_wt_nonneg R lam hlam u
  refine div_le_one_of_le₀ (sum_le_sum fun I _ => ?_) (sum_nonneg fun I _ => hw I)
  unfold ind
  split_ifs
  · simp
  · simp [hw I]

omit [DecidableEq α] in
/-- The parent occupancy with activity in `[0, L]` and inputs in `[0, 1]` is at most `L/(1+L)`. -/
lemma c5_msg_parOcc_le {lam0 L : ℝ} (hl0 : 0 ≤ lam0) (hlL : lam0 ≤ L) (p : α → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) : parOcc lam0 p ≤ L / (1 + L) := by
  unfold parOcc
  have hX0 : 0 ≤ ∏ i, (1 - p i) := prod_nonneg fun i _ => sub_nonneg.2 (hp1 i)
  have hX1 : ∏ i, (1 - p i) ≤ 1 :=
    prod_le_one₀ (fun i _ => sub_nonneg.2 (hp1 i)) (fun i _ => by linarith [hp0 i])
  have hy0 : 0 ≤ lam0 * ∏ i, (1 - p i) := mul_nonneg hl0 hX0
  have hyL : lam0 * ∏ i, (1 - p i) ≤ L :=
    le_trans (mul_le_of_le_one_right hl0 hX1) hlL
  have hL0 : 0 ≤ L := le_trans hl0 hlL
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

end Helpers

/-- **(C5) on Gibbs messages** (node `c5_msg`; verbatim restatement of the frozen statement), from
the frozen statements `tree_rec` (hypothesis `H_tree_rec`, at `α : Type`) and `c5_alpha`
(hypothesis `H_c5_alpha`). heat.md (H6): "By (C5) the norm with counting measure on level `h` is
consequently at most …"; (H12): "The powered sum for the chosen products follows from (C5)";
clocks.md (C5): "There exist `p_*>2` … `E_i(e^{h min(t,1)} d√(pp_i))^{p_*}≤1`". On a heat tree
the message weights `√(p_vp_{vi})` satisfy the (C5) row condition at every noninitial vertex, for
every exponent in `(0, ρ]`, and a bounded root factor at the root (degree `≤ d+1`). -/
theorem c5_msg
    (H_tree_rec : ∀ {α : Type} [Fintype α] [DecidableEq α] (S : Finset (List α))
      (lam : List α → ℝ), (∀ v ∈ S, 0 ≤ lam v) → ∀ (v : List α),
      occMsg S lam v = if v ∈ S then parOcc (lam v) (fun i => occMsg S lam (v ++ [i])) else 0)
    (H_c5_alpha : ∀ {d : ℕ}, 2 ≤ d → ∀ {pbar : ℝ}, 0 ≤ pbar → pbar < 1 →
      ∃ s : ℝ, 0 < s ∧ ∀ b : ℝ, 0 < b → b ≤ 2 + 2 * s →
        ∀ (α : Type) [Fintype α] [DecidableEq α] (lam : ℝ), 0 ≤ lam → lam ≤ lamc d →
          ∀ p : α → ℝ, (∀ i, 0 ≤ p i) → (∀ i, p i ≤ pbar) →
            (univ.filter (fun i => p i ≠ 0)).card ≤ d →
              (d : ℝ)⁻¹ * ∑ i, ((d : ℝ) * Real.sqrt (parOcc lam p * p i)) ^ b ≤ 1)
    {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) :
    ∃ ρ : ℝ, 2 < ρ ∧ ∀ b : ℝ, 0 < b → b ≤ ρ →
      ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ),
        HeatTree d lamLo S lam →
          (∀ v : List α, v ≠ [] → (d : ℝ)⁻¹ * ∑ i, ((d : ℝ) * msgRow S lam v i) ^ b ≤ 1) ∧
          ((d : ℝ)⁻¹ * ∑ i, ((d : ℝ) * msgRow S lam [] i) ^ b ≤ ((d : ℝ) + 1) * (d : ℝ) ^ b) := by
  have hL : 0 < lamc d := lamc_pos hd
  have hp0 : 0 ≤ lamc d / (1 + lamc d) := div_nonneg hL.le (by linarith)
  have hp1 : lamc d / (1 + lamc d) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  obtain ⟨s, hs, hrow⟩ := H_c5_alpha hd hp0 hp1
  refine ⟨2 + 2 * s, by linarith, fun b hb hbρ α _ _ S lam hS => ?_⟩
  have hlam : ∀ v ∈ S, 0 ≤ lam v := fun v hv => le_trans hlo.le (hS.lam_lo v hv)
  have hnn : ∀ u, 0 ≤ occMsg S lam u := c5_msg_occMsg_nonneg S lam hlam
  have hle1 : ∀ u, occMsg S lam u ≤ 1 := c5_msg_occMsg_le_one S lam hlam
  have hpb : ∀ u, occMsg S lam u ≤ lamc d / (1 + lamc d) := fun u => by
    rw [H_tree_rec S lam hlam u]
    split_ifs with hu
    · exact c5_msg_parOcc_le (hlam u hu) (hS.lam_hi u hu) _ (fun i => hnn _) (fun i => hle1 _)
    · exact hp0
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  refine ⟨fun v hv => ?_, ?_⟩
  · by_cases hvS : v ∈ S
    · have e : ∀ i, msgRow S lam v i = Real.sqrt (parOcc (lam v)
          (fun i => occMsg S lam (v ++ [i])) * occMsg S lam (v ++ [i])) := fun i => by
        unfold msgRow
        rw [H_tree_rec S lam hlam v, if_pos hvS]
      simp only [e]
      refine hrow b hb hbρ α (lam v) (hlam v hvS) (hS.lam_hi v hvS) _ (fun i => hnn _)
        (fun i => hpb _) ?_
      refine le_trans (card_le_card ?_) (hS.branch v hv)
      intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      by_contra hc
      exact hi (by rw [H_tree_rec S lam hlam (v ++ [i]), if_neg hc])
    · have e : ∀ i, msgRow S lam v i = 0 := fun i => by
        unfold msgRow
        rw [H_tree_rec S lam hlam v, if_neg hvS, zero_mul, Real.sqrt_zero]
      simp only [e, mul_zero, Real.zero_rpow hb.ne', sum_const_zero]
      norm_num
  · have hrow1 : ∀ i, msgRow S lam [] i ≤ 1 := fun i =>
      Real.sqrt_le_one.2 (mul_le_one₀ (hle1 _) (hnn _) (hle1 _))
    have hterm : ∀ i, ((d : ℝ) * msgRow S lam [] i) ^ b ≤ (d : ℝ) ^ b := fun i =>
      Real.rpow_le_rpow (mul_nonneg hd0.le (msgRow_nonneg _ _ _ _))
        (mul_le_of_le_one_right hd0.le (hrow1 i)) hb.le
    have hsum : ∑ i, ((d : ℝ) * msgRow S lam [] i) ^ b ≤ ((d : ℝ) + 1) * (d : ℝ) ^ b := by
      calc ∑ i, ((d : ℝ) * msgRow S lam [] i) ^ b ≤ ∑ _i : α, (d : ℝ) ^ b :=
            sum_le_sum fun i _ => hterm i
        _ = (Fintype.card α : ℝ) * (d : ℝ) ^ b := by rw [sum_const, card_univ, nsmul_eq_mul]
        _ ≤ ((d : ℝ) + 1) * (d : ℝ) ^ b :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hS.card_le)
              (Real.rpow_nonneg hd0.le _)
    have hS0 : 0 ≤ ∑ i, ((d : ℝ) * msgRow S lam [] i) ^ b :=
      sum_nonneg fun i _ => Real.rpow_nonneg (mul_nonneg hd0.le (msgRow_nonneg _ _ _ _)) _
    have hinv : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ d))
    calc (d : ℝ)⁻¹ * ∑ i, ((d : ℝ) * msgRow S lam [] i) ^ b
        ≤ 1 * ∑ i, ((d : ℝ) * msgRow S lam [] i) ^ b := mul_le_mul_of_nonneg_right hinv hS0
      _ ≤ ((d : ℝ) + 1) * (d : ℝ) ^ b := by rw [one_mul]; exact hsum

end CritFPTAS.SCHeat.N

namespace CritFPTAS.SCHeat

open CritFPTAS CritFPTAS.SCAng CritFPTAS.SCRP CritFPTAS.SCAn.Poisson

/-- **(C5) on Gibbs messages**, the name requested by the planning workflow: the same statement as
`N.c5_msg` (the implication from the frozen `tree_rec` and `c5_alpha`, in `may_assume` order, to
the frozen `c5_msg`). -/
theorem c5_msg_proof
    (H_tree_rec : ∀ {α : Type} [Fintype α] [DecidableEq α] (S : Finset (List α))
      (lam : List α → ℝ), (∀ v ∈ S, 0 ≤ lam v) → ∀ (v : List α),
      occMsg S lam v = if v ∈ S then parOcc (lam v) (fun i => occMsg S lam (v ++ [i])) else 0)
    (H_c5_alpha : ∀ {d : ℕ}, 2 ≤ d → ∀ {pbar : ℝ}, 0 ≤ pbar → pbar < 1 →
      ∃ s : ℝ, 0 < s ∧ ∀ b : ℝ, 0 < b → b ≤ 2 + 2 * s →
        ∀ (α : Type) [Fintype α] [DecidableEq α] (lam : ℝ), 0 ≤ lam → lam ≤ lamc d →
          ∀ p : α → ℝ, (∀ i, 0 ≤ p i) → (∀ i, p i ≤ pbar) →
            (univ.filter (fun i => p i ≠ 0)).card ≤ d →
              (d : ℝ)⁻¹ * ∑ i, ((d : ℝ) * Real.sqrt (parOcc lam p * p i)) ^ b ≤ 1)
    {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) :
    ∃ ρ : ℝ, 2 < ρ ∧ ∀ b : ℝ, 0 < b → b ≤ ρ →
      ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ),
        HeatTree d lamLo S lam →
          (∀ v : List α, v ≠ [] → (d : ℝ)⁻¹ * ∑ i, ((d : ℝ) * msgRow S lam v i) ^ b ≤ 1) ∧
          ((d : ℝ)⁻¹ * ∑ i, ((d : ℝ) * msgRow S lam [] i) ^ b ≤ ((d : ℝ) + 1) * (d : ℝ) ^ b) :=
  N.c5_msg H_tree_rec H_c5_alpha hd hlo

end CritFPTAS.SCHeat
