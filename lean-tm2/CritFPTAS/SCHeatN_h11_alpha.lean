import CritFPTAS.SCHeatDefs
import CritFPTAS.SCHeatN_psh_angTree

/-!
# SC-HEAT node `h11_alpha` — proof (node file)

Obligation `scheat`; design log `formalization/reports/SCHEAT-design.md` (§10.3 plan, §11 table).
This file proves the frozen statement `CritFPTAS.SCHeat.h11_alpha` of `SCHeatNodes.lean` (line 416)
as `CritFPTAS.SCHeat.h11_alpha_proof`, from its two `may_assume` entries taken as explicit
hypotheses:
* `H_rp_mvt`: the frozen statement `CritFPTAS.SCRP.rp_mvt` (`SCRPNodes.lean`), verbatim, at the
  universe `Type` (the only universe the conclusion uses; it is `@SCRP.rp_mvt.{0}`);
* `H_c5_alpha`: the frozen statement `CritFPTAS.SCHeat.c5_alpha` (`SCHeatNodes.lean`), verbatim.
It does **not** import `SCHeatNodes` or `SCRPNodes`.

heat.md (H11): "a simultaneous change of a set of pins of depth `k` changes the root prediction by
at most `C(d^{−k}#{changed occurrences})^{1−1/b}`. Indeed apply the chain rule through depth `k−1`
and then Hölder to the powered derivative mass at each point of interpolation"; "All child
coefficients in angle still obey (C5)"; CORRECTIONS R-A5 (a): "the initial row (`d+1` children)
costs a constant".

Proof (as `SCHeat.heat_H11`).
* `rp_mvt` gives the intermediate angle tree `ys` with
  `|y[] − y'[]| ≤ Σ_{σ∈S} pathW (angDer ys) σ · |y σ − y' σ| ≤ A₀ Σ_{σ∈S} pathW (angDer ys) σ`.
* Edge weights `a γ i := angDer ys γ i` at unstopped interior `γ` (depth `< R`, no prefix in `S`)
  and `0` elsewhere; on every route to `S` they agree with `angDer ys` (`N.pathW_congr_route`).
* Every child of an unstopped interior node has `ys ∈ [0, A₀]` (on `S`: `uIcc`; unstopped
  interior: `angA ∈ [0, A₀]` since `∏ sech ≤ 1`; unstopped leaves: `ys = y`), so its occupancy
  `tanh²(ys) ≤ β = λ_c/(1+λ_c)` (`N.tanh_sq_le_beta`).
* The live slots of `ys` are among those of `y` or `y'` (on `S`: `uIcc 0 0 = {0}`; leaves:
  `ys = y`; interior: `angA λ x = 0 ↔ √λ = 0`, `h11a_angA_eq_zero_iff`).
* Noninitial rows: `a γ i = √(parOcc (act γ) p · pᵢ)` with `pᵢ = tanh²(ys(γi))` (by
  `SCRP.tanh_sq_angA`), at most `d` nonzero `pᵢ`, so `c5_alpha` gives the (C5) row `≤ 1`.
  Root row: at most `d+1` nonzero terms, each `(d·a)^b ≤ d^b ≤ d^ρ` (`a ≤ 1`), so
  `≤ K := d⁻¹(d+1)d^ρ`.
* `SCAng.psh_uniform` (generic alphabet) gives `Σ_{σ∈S} pathW a σ ≤ K^{1/b}(Σ d^{−|σ|})^{1−1/b}`,
  and `K^{1/b} ≤ K`. Constants: `ρ = 2 + 2s` (`s` from `c5_alpha` at `p̄ = β`), `C = A₀·K`.

Reused: `SCAng.psh_uniform`, `SCAng.pathW_nonneg`, `SCAng.PrefixFree`, `SCRP.angDer`,
`SCRP.angDer_nonneg`, `SCRP.tanh_sq_angA`, `N.pathW_congr_route`, `N.tanh_sq_le_beta`
(`SCHeatN_psh_angTree`), `CritFPTAS.lamc_pos`, `CritFPTAS.am_y0_nonneg`, `CritFPTAS.am_y0_le_A0`;
the α-versions `h11a_prod_sech_pos`, `h11a_prod_sech_le_one`, `h11a_angA_nonneg`,
`h11a_angA_le_A0` follow `CriticalCounting.prod_sech_pos`, `prod_sech_le_one`, `angF_nonneg`,
`angF_le` and `SCAng.angF_le_A0` (stated there on `Fin k` only). Mathlib `List.prefix_concat_iff`,
`Set.uIcc_subset_Icc`, `Set.uIcc_self`, `Real.arsinh_eq_zero_iff`, `Real.arsinh_nonneg_iff`,
`Real.abs_tanh_lt_one`, `Real.sqrt_sq_eq_abs`, `Real.rpow_le_rpow_of_exponent_le`,
`Finset.sum_filter_ne_zero`, `Finset.sum_le_card_nsmul`.
-/

noncomputable section

open Finset

namespace CritFPTAS.SCHeat.N

open CritFPTAS CritFPTAS.SCAng CritFPTAS.SCRP

section Helpers

variable {α : Type*} [Fintype α]

/-- `∏ sech > 0` over any alphabet (`CriticalCounting.prod_sech_pos` on `Fin k`). -/
lemma h11a_prod_sech_pos (y : α → ℝ) : 0 < ∏ i, (Real.cosh (y i))⁻¹ :=
  prod_pos fun _ _ => inv_pos.2 (Real.cosh_pos _)

/-- `∏ sech ≤ 1` over any alphabet (`CriticalCounting.prod_sech_le_one` on `Fin k`). -/
lemma h11a_prod_sech_le_one (y : α → ℝ) : ∏ i, (Real.cosh (y i))⁻¹ ≤ 1 :=
  prod_le_one₀ (fun _ _ => (inv_pos.2 (Real.cosh_pos _)).le)
    (fun _ _ => inv_le_one_of_one_le₀ (Real.one_le_cosh _))

/-- `angA ≥ 0` (`CriticalCounting.angF_nonneg` on `Fin k`). -/
lemma h11a_angA_nonneg (lam : ℝ) (y : α → ℝ) : 0 ≤ angA lam y := by
  unfold angA
  rw [Real.arsinh_nonneg_iff]
  exact mul_nonneg (Real.sqrt_nonneg _) (h11a_prod_sech_pos y).le

/-- `angA ≤ A₀` for activities `≤ λ_c` (`SCAng.angF_le_A0` on `Fin k`). -/
lemma h11a_angA_le_A0 {d : ℕ} {lam : ℝ} (hl : lam ≤ lamc d) (y : α → ℝ) :
    angA lam y ≤ am_A0 d := by
  unfold angA am_A0
  refine Real.arsinh_le_arsinh.2 ?_
  calc Real.sqrt lam * ∏ i, (Real.cosh (y i))⁻¹ ≤ Real.sqrt lam * 1 :=
        mul_le_mul_of_nonneg_left (h11a_prod_sech_le_one y) (Real.sqrt_nonneg _)
    _ = Real.sqrt lam := mul_one _
    _ ≤ Real.sqrt (lamc d) := Real.sqrt_le_sqrt hl

/-- `angA λ x = 0 ↔ √λ = 0`: whether an interior angle vanishes depends only on the activity. -/
lemma h11a_angA_eq_zero_iff (lam : ℝ) (y : α → ℝ) : angA lam y = 0 ↔ Real.sqrt lam = 0 := by
  unfold angA
  rw [Real.arsinh_eq_zero_iff, mul_eq_zero]
  constructor
  · rintro (h | h)
    · exact h
    · exact absurd h (h11a_prod_sech_pos y).ne'
  · intro h
    exact Or.inl h

omit [Fintype α] in
/-- The absolute angular derivative is at most `1`. -/
lemma h11a_angDer_le_one (y : List α → ℝ) (γ : List α) (i : α) : angDer y γ i ≤ 1 := by
  unfold angDer
  rw [abs_mul]
  have h1 := (Real.abs_tanh_lt_one (y γ)).le
  have h2 := (Real.abs_tanh_lt_one (y (γ ++ [i]))).le
  nlinarith [abs_nonneg (Real.tanh (y γ)), abs_nonneg (Real.tanh (y (γ ++ [i])))]

end Helpers

section Tree

variable {α : Type*} [DecidableEq α]

/-- A child of an unstopped node is in `S` or is itself unstopped. -/
lemma h11a_child_cases {S : Finset (List α)} {γ : List α} (hγ : ∀ σ ∈ S, ¬ σ <+: γ) (j : α) :
    γ ++ [j] ∈ S ∨ (∀ σ ∈ S, ¬ σ <+: γ ++ [j]) := by
  by_cases h : ∃ σ ∈ S, σ <+: γ ++ [j]
  · obtain ⟨σ, hσ, hp⟩ := h
    rcases List.prefix_concat_iff.1 hp with h | h
    · left; rw [← h]; exact hσ
    · exact absurd h (hγ σ hσ)
  · right
    intro σ h1 h2
    exact h ⟨σ, h1, h2⟩

omit [DecidableEq α] in
/-- The proper prefixes of a member of a prefix-free set are unstopped. -/
lemma h11a_take_unstopped {S : Finset (List α)} (hS : PrefixFree S) {σ : List α} (hσ : σ ∈ S)
    {t : ℕ} (ht : t < σ.length) : ∀ σ' ∈ S, ¬ σ' <+: σ.take t := fun σ' hσ' hp => by
  have hvlen : (σ.take t).length = t := by rw [List.length_take]; omega
  have h1 : σ' = σ := hS σ' hσ' σ hσ (hp.trans (List.take_prefix t σ))
  have := hp.length_le
  rw [h1] at this
  omega

end Tree

end CritFPTAS.SCHeat.N

namespace CritFPTAS.SCHeat

open CritFPTAS CritFPTAS.SCAng CritFPTAS.SCRP

set_option linter.unusedVariables false in
/-- **(H11)/PSH on a general alphabet** (node `h11_alpha`), the name requested by the planning
workflow: the implication from the frozen statements `SCRP.rp_mvt` (at the universe `Type`) and
`SCHeat.c5_alpha` (its two `may_assume` entries, verbatim) to the frozen statement
`SCHeat.h11_alpha`. heat.md (H11): "Therefore a simultaneous change of a set of pins of depth `k`
changes the root prediction by at most `C(d^{−k}#{changed occurrences})^{1−1/b}`. Indeed apply the
chain rule through depth `k−1` and then Hölder to the powered derivative mass at each point of
interpolation". (The binder names inside the two hypotheses are kept verbatim from the frozen
statements, hence the unused-variables linter is off for this declaration.) -/
theorem h11_alpha_proof
    (H_rp_mvt : ∀ {α : Type} [Fintype α] [DecidableEq α] (R : ℕ) (act : List α → ℝ)
      (y y' : List α → ℝ) (S : Finset (List α)) (hS : PrefixFree S)
      (hSR : ∀ σ ∈ S, σ.length ≤ R)
      (hy : ∀ γ : List α, γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) →
        y γ = angA (act γ) (fun i => y (γ ++ [i])))
      (hy' : ∀ γ : List α, γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) →
        y' γ = angA (act γ) (fun i => y' (γ ++ [i])))
      (hleaf : ∀ γ : List α, γ.length = R → (∀ σ ∈ S, ¬ σ <+: γ) → y γ = y' γ),
      ∃ ys : List α → ℝ,
        (∀ γ : List α, γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) →
          ys γ = angA (act γ) (fun i => ys (γ ++ [i]))) ∧
        (∀ γ : List α, γ.length = R → (∀ σ ∈ S, ¬ σ <+: γ) → ys γ = y γ) ∧
        (∀ σ ∈ S, ys σ ∈ Set.uIcc (y σ) (y' σ)) ∧
        |y [] - y' []| ≤ ∑ σ ∈ S, pathW (angDer ys) σ * |y σ - y' σ|)
    (H_c5_alpha : ∀ {d : ℕ} (hd : 2 ≤ d) {pbar : ℝ} (hp0 : 0 ≤ pbar) (hp1 : pbar < 1),
      ∃ s : ℝ, 0 < s ∧ ∀ b : ℝ, 0 < b → b ≤ 2 + 2 * s →
        ∀ (α : Type) [Fintype α] [DecidableEq α] (lam : ℝ), 0 ≤ lam → lam ≤ lamc d →
          ∀ p : α → ℝ, (∀ i, 0 ≤ p i) → (∀ i, p i ≤ pbar) →
            (univ.filter (fun i => p i ≠ 0)).card ≤ d →
              (d : ℝ)⁻¹ * ∑ i, ((d : ℝ) * Real.sqrt (parOcc lam p * p i)) ^ b ≤ 1)
    {d : ℕ} (hd : 2 ≤ d) :
    ∃ ρ C : ℝ, 2 < ρ ∧ 0 ≤ C ∧ ∀ b : ℝ, 1 ≤ b → b ≤ ρ →
      ∀ (α : Type) [Fintype α] [DecidableEq α] (R : ℕ) (act y y' : List α → ℝ)
        (S : Finset (List α)), PrefixFree S → (∀ σ ∈ S, σ.length ≤ R) →
        (∀ γ : List α, γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) →
          (univ.filter (fun i => y (γ ++ [i]) ≠ 0 ∨ y' (γ ++ [i]) ≠ 0)).card ≤
            if γ = [] then d + 1 else d) →
        (∀ γ : List α, γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) → 0 ≤ act γ ∧ act γ ≤ lamc d) →
        (∀ γ : List α, γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) →
          y γ = angA (act γ) (fun i => y (γ ++ [i]))) →
        (∀ γ : List α, γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) →
          y' γ = angA (act γ) (fun i => y' (γ ++ [i]))) →
        (∀ γ : List α, γ.length = R → (∀ σ ∈ S, ¬ σ <+: γ) → y γ = y' γ) →
        (∀ γ : List α, γ.length = R → (∀ σ ∈ S, ¬ σ <+: γ) → 0 ≤ y γ ∧ y γ ≤ am_A0 d) →
        (∀ σ ∈ S, (0 ≤ y σ ∧ y σ ≤ am_A0 d) ∧ (0 ≤ y' σ ∧ y' σ ≤ am_A0 d)) →
          |y [] - y' []| ≤ C * (∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length) ^ (1 - b⁻¹) := by
  have hlc := lamc_pos hd
  set β : ℝ := lamc d / (1 + lamc d) with hβ
  have hβ0 : 0 ≤ β := by positivity
  have hβ1 : β < 1 := by rw [hβ, div_lt_one (by linarith)]; linarith
  obtain ⟨s, hs, hc5⟩ := H_c5_alpha hd hβ0 hβ1
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hd0 : (0 : ℝ) < d := by linarith
  set ρ : ℝ := 2 + 2 * s with hρ
  set K : ℝ := (d : ℝ)⁻¹ * ((d : ℝ) + 1) * (d : ℝ) ^ ρ with hK
  have hK1 : 1 ≤ K := by
    have h1 : 1 ≤ (d : ℝ)⁻¹ * ((d : ℝ) + 1) := by
      rw [inv_mul_eq_div, le_div_iff₀ hd0]; linarith
    have h2 : 1 ≤ (d : ℝ) ^ ρ := Real.one_le_rpow hd1 (by linarith)
    exact one_le_mul_of_one_le_of_one_le h1 h2
  have hA0 : 0 ≤ am_A0 d := (am_y0_nonneg d).trans (am_y0_le_A0 hd)
  refine ⟨ρ, am_A0 d * K, by linarith, mul_nonneg hA0 (by linarith),
    fun b hb hbρ α _ _ R act y y' S hS hSR hlive hact hy hy' hleaf hleafr hSv => ?_⟩
  have hb0 : 0 < b := by linarith
  obtain ⟨ys, hys, hysl, hysS, hmvt⟩ := H_rp_mvt R act y y' S hS hSR hy hy' hleaf
  -- the live range of `ys` at the children of unstopped interior nodes
  have hrange : ∀ γ : List α, γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) → ∀ j : α,
      0 ≤ ys (γ ++ [j]) ∧ ys (γ ++ [j]) ≤ am_A0 d := by
    intro γ hγR hγu j
    rcases N.h11a_child_cases hγu j with hm | hu
    · have h := Set.uIcc_subset_Icc (Set.mem_Icc.2 (hSv _ hm).1) (Set.mem_Icc.2 (hSv _ hm).2)
        (hysS _ hm)
      exact Set.mem_Icc.1 h
    · have hlen : (γ ++ [j]).length ≤ R := by simp; omega
      rcases lt_or_eq_of_le hlen with hlt | heq
      · obtain ⟨ha0, ha1⟩ := hact _ hlt hu
        rw [hys _ hlt hu]
        exact ⟨N.h11a_angA_nonneg _ _, N.h11a_angA_le_A0 ha1 _⟩
      · rw [hysl _ heq hu]
        exact hleafr _ heq hu
  -- the live slots of `ys` are live slots of `y` or `y'`
  have hlive' : ∀ γ : List α, γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) → ∀ j : α,
      ys (γ ++ [j]) ≠ 0 → y (γ ++ [j]) ≠ 0 ∨ y' (γ ++ [j]) ≠ 0 := by
    intro γ hγR hγu j hne
    rcases N.h11a_child_cases hγu j with hm | hu
    · by_contra hc
      push Not at hc
      have h := hysS _ hm
      rw [hc.1, hc.2, Set.uIcc_self, Set.mem_singleton_iff] at h
      exact hne h
    · have hlen : (γ ++ [j]).length ≤ R := by simp; omega
      rcases lt_or_eq_of_le hlen with hlt | heq
      · left
        intro hz
        rw [hys _ hlt hu] at hne
        rw [hy _ hlt hu] at hz
        exact hne ((N.h11a_angA_eq_zero_iff _ _).2 ((N.h11a_angA_eq_zero_iff _ _).1 hz))
      · left
        rw [hysl _ heq hu] at hne
        exact hne
  -- the edge weights
  classical
  set a : List α → α → ℝ := fun γ i =>
    if γ.length < R ∧ (∀ σ ∈ S, ¬ σ <+: γ) then angDer ys γ i else 0 with ha
  have ha0 : ∀ γ i, 0 ≤ a γ i := fun γ i => by
    simp only [ha]; split_ifs
    · exact angDer_nonneg _ _ _
    · exact le_rfl
  have ha1 : ∀ γ i, a γ i ≤ 1 := fun γ i => by
    simp only [ha]; split_ifs
    · exact N.h11a_angDer_le_one _ _ _
    · exact zero_le_one
  -- a nonzero weight sits at an unstopped interior node and a live child
  have hnz : ∀ γ i, a γ i ≠ 0 →
      (γ.length < R ∧ (∀ σ ∈ S, ¬ σ <+: γ)) ∧ (y (γ ++ [i]) ≠ 0 ∨ y' (γ ++ [i]) ≠ 0) := by
    intro γ i hne
    by_cases hin : γ.length < R ∧ (∀ σ ∈ S, ¬ σ <+: γ)
    · refine ⟨hin, hlive' γ hin.1 hin.2 i fun hz => hne ?_⟩
      simp only [ha, if_pos hin]
      unfold angDer
      rw [hz, Real.tanh_zero, mul_zero, abs_zero]
    · exact absurd (by simp only [ha, if_neg hin]) hne
  have hterm_le : ∀ γ i, ((d : ℝ) * a γ i) ^ b ≤ (d : ℝ) ^ ρ := fun γ i => by
    have h1 : (d : ℝ) * a γ i ≤ d := by
      have := mul_le_mul_of_nonneg_left (ha1 γ i) hd0.le; linarith
    exact (Real.rpow_le_rpow (mul_nonneg hd0.le (ha0 γ i)) h1 hb0.le).trans
      (Real.rpow_le_rpow_of_exponent_le hd1 hbρ)
  -- the root row
  have hroot : (d : ℝ)⁻¹ * ∑ i, ((d : ℝ) * a [] i) ^ b ≤ K := by
    have hcard : (univ.filter (fun i => ((d : ℝ) * a [] i) ^ b ≠ 0)).card ≤ d + 1 := by
      by_cases hin : ([] : List α).length < R ∧ (∀ σ ∈ S, ¬ σ <+: ([] : List α))
      · refine (card_le_card fun i hi => ?_).trans ((hlive [] hin.1 hin.2).trans (by simp))
        simp only [mem_filter, mem_univ, true_and] at hi ⊢
        refine (hnz [] i fun hz => hi ?_).2
        rw [hz, mul_zero, Real.zero_rpow hb0.ne']
      · have : univ.filter (fun i => ((d : ℝ) * a [] i) ^ b ≠ 0) = ∅ := by
          refine filter_eq_empty_iff.2 fun i _ => ?_
          have hz : a [] i = 0 := by simp only [ha, if_neg hin]
          rw [hz, mul_zero, Real.zero_rpow hb0.ne']
          exact fun h => h rfl
        rw [this, card_empty]
        omega
    rw [← sum_filter_ne_zero]
    calc (d : ℝ)⁻¹ * ∑ i ∈ univ.filter (fun i => ((d : ℝ) * a [] i) ^ b ≠ 0),
          ((d : ℝ) * a [] i) ^ b
        ≤ (d : ℝ)⁻¹ * ((univ.filter (fun i => ((d : ℝ) * a [] i) ^ b ≠ 0)).card •
            (d : ℝ) ^ ρ) :=
          mul_le_mul_of_nonneg_left (sum_le_card_nsmul _ _ _ fun i _ => hterm_le [] i)
            (inv_nonneg.2 hd0.le)
      _ ≤ (d : ℝ)⁻¹ * (((d : ℝ) + 1) * (d : ℝ) ^ ρ) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hd0.le)
          rw [nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hd0.le _)
          exact_mod_cast hcard
      _ = K := by rw [hK]; ring
  -- the noninitial rows: (C5)
  have hrow : ∀ γ : List α, γ ≠ [] → (d : ℝ)⁻¹ * ∑ i, ((d : ℝ) * a γ i) ^ b ≤ 1 := by
    intro γ hγ
    by_cases hin : γ.length < R ∧ (∀ σ ∈ S, ¬ σ <+: γ)
    · obtain ⟨hγR, hγu⟩ := hin
      obtain ⟨hl0, hl1⟩ := hact γ hγR hγu
      set p : α → ℝ := fun i => Real.tanh (ys (γ ++ [i])) ^ 2 with hp
      have hpar : parOcc (act γ) p = Real.tanh (ys γ) ^ 2 := by
        rw [hys γ hγR hγu, tanh_sq_angA hl0]
      have hpβ : ∀ i, p i ≤ β := fun i =>
        N.tanh_sq_le_beta hd (hrange γ hγR hγu i).1 (hrange γ hγR hγu i).2
      have hpcard : (univ.filter (fun i => p i ≠ 0)).card ≤ d := by
        have h := hlive γ hγR hγu
        rw [if_neg hγ] at h
        refine (card_le_card fun i hi => ?_).trans h
        simp only [mem_filter, mem_univ, true_and] at hi ⊢
        refine hlive' γ hγR hγu i fun hz => hi ?_
        simp only [hp, hz, Real.tanh_zero]
        norm_num
      have hc := hc5 b hb0 hbρ α (act γ) hl0 hl1 p (fun i => sq_nonneg _)
        hpβ hpcard
      have he : ∀ i, a γ i = Real.sqrt (parOcc (act γ) p * p i) := fun i => by
        simp only [ha, if_pos (And.intro hγR hγu)]
        rw [hpar]
        unfold angDer
        simp only [hp]
        rw [← mul_pow, Real.sqrt_sq_eq_abs]
      simpa only [he] using hc
    · have hz : ∀ i, a γ i = 0 := fun i => by simp only [ha, if_neg hin]
      simp only [hz, mul_zero, Real.zero_rpow hb0.ne', sum_const_zero]
      norm_num
  -- PSH (Hölder at first entrance) on the generic alphabet
  have hpsh := psh_uniform a ha0 hd0 hb hK1 hroot hrow S hS
  have hroute : ∀ σ ∈ S, pathW (angDer ys) σ = pathW a σ := fun σ hσ =>
    N.pathW_congr_route _ _ σ fun t ht => by
      have hvlen : (σ.take t).length = t := by rw [List.length_take]; omega
      have hin : (σ.take t).length < R ∧ (∀ σ' ∈ S, ¬ σ' <+: σ.take t) :=
        ⟨by have := hSR σ hσ; omega, N.h11a_take_unstopped hS hσ ht⟩
      simp only [ha, if_pos hin]
  have hKb : K ^ b⁻¹ ≤ K := by
    have := Real.rpow_le_rpow_of_exponent_le hK1 (inv_le_one_of_one_le₀ hb)
    rwa [Real.rpow_one] at this
  have hX : 0 ≤ (∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length) ^ (1 - b⁻¹) :=
    Real.rpow_nonneg (sum_nonneg fun σ _ => by positivity) _
  calc |y [] - y' []| ≤ ∑ σ ∈ S, pathW (angDer ys) σ * |y σ - y' σ| := hmvt
    _ ≤ ∑ σ ∈ S, pathW (angDer ys) σ * am_A0 d := by
        refine sum_le_sum fun σ hσ => mul_le_mul_of_nonneg_left ?_
          (pathW_nonneg (angDer_nonneg ys) σ)
        obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hSv σ hσ
        rw [abs_sub_le_iff]; constructor <;> linarith
    _ = am_A0 d * ∑ σ ∈ S, pathW a σ := by
        rw [← sum_mul, mul_comm, sum_congr rfl hroute]
    _ ≤ am_A0 d * (K ^ b⁻¹ * (∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length) ^ (1 - b⁻¹)) :=
        mul_le_mul_of_nonneg_left hpsh hA0
    _ ≤ am_A0 d * (K * (∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length) ^ (1 - b⁻¹)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hKb hX) hA0
    _ = am_A0 d * K * (∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length) ^ (1 - b⁻¹) := by ring

end CritFPTAS.SCHeat
