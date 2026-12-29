import CritFPTAS.SCHeatDefs
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# SC-HEAT node `h2r` — proof (node file)

Obligation `scheat`; design log `formalization/reports/SCHEAT-design.md` (§11.2 convention, §11.3
plan). This file proves the frozen statement `CritFPTAS.SCHeat.h2r` of `SCHeatNodes.lean`
(restated verbatim below as `CritFPTAS.SCHeat.N.h2r`, with the alias
`CritFPTAS.SCHeat.h2r_proof`) from its single `may_assume` entry `h2u`, taken as the explicit
hypothesis `H_h2u` (verbatim the frozen statement of `h2u`; its alphabet is `α : Type`, so no
universe parameter is needed). It does **not** import `SCHeatNodes`.

C-3 §3: "**Corollary R.** `θ^B≤θ^∞` and `Σ_hε_h<∞`. ∎"

Proof. Take `ρ`, and for `b ∈ [2, ρ]` the constants `h₀, C, K` and the family `a` of `h2u`; keep
`ρ, h₀, K, a` and enlarge the constant to `C' = C·(1 + M)`.
* `h2r_epsH_le`: `ε_h ≤ A q^h` for all `h`, with `q = d^{−1/4} < 1` and `A = d^{h₀/4} + C_ε`, where
  `SCRP.rp_eps` (base `√d`, `ε = 1/2`) gives `e^{C√h} ≤ C_ε d^{h/4}`; for `h ≤ h₀`,
  `1 ≤ d^{h₀/4} q^h`.
* `h2r_geom_sum`: `Σ_{t<m} q^{l−t} ≤ 1/(1−q)` for `m ≤ l+1` (reflection and the geometric series).
  Hence `h2r_sum_epsH_le`: `Σ_{t ≤ l−h₀} ε_{l−t} ≤ M := A/(1−q)`, uniformly in `l`.
* `h2r_exp_le`: for `t ≤ l`, `KΣ_{t'<t}θ^B + KΣ_{t<t'<l}θ^∞ ≤ KΣ_{t'<l}θ^∞`
  (`thetaB_le_thetaInf`; `range t ∪ Ioo t l ⊆ range l`, disjoint; `thetaInf_nonneg`).
* Identity: unchanged. `ℓ^b` bound: `C ≤ C'`. Lemma B with `C'`: `C ≤ C'` and `epsH` is monotone in
  its constant (`h2r_epsH_mono`). Corollary R: Lemma B, then `h2r_exp_le` in every term, then
  `h2r_sum_epsH_le`, and `C·M ≤ C'`.

Reused: `SCRP.rp_eps`, `SCHeat.thetaB_le_thetaInf`, `SCHeat.thetaInf_nonneg` (and the definitions
`epsH`, `thetaB`, `thetaInf` of `SCHeatDefs`); Mathlib `Finset.sum_range_reflect`,
`geom_sum_Ico_le_of_lt_one`, `pow_le_pow_of_le_one`, `Finset.sum_union`,
`Finset.sum_le_sum_of_subset_of_nonneg`, `Real.sqrt_eq_rpow`, `Real.rpow_mul`, `Real.rpow_natCast`.
No new definitions.
-/

noncomputable section

open Finset

namespace CritFPTAS.SCHeat.N

open CritFPTAS CritFPTAS.SCAng CritFPTAS.SCRP CritFPTAS.SCAn.Poisson

/-- The rates `ε_h` are nonnegative. -/
lemma h2r_epsH_nonneg (d : ℕ) (C : ℝ) (h₀ h : ℕ) : 0 ≤ epsH d C h₀ h := by
  unfold epsH
  split_ifs
  · exact zero_le_one
  · positivity

/-- The rates `ε_h` are monotone in their constant `C`. -/
lemma h2r_epsH_mono (d : ℕ) {C C' : ℝ} (hCC : C ≤ C') (h₀ h : ℕ) :
    epsH d C h₀ h ≤ epsH d C' h₀ h := by
  unfold epsH
  split_ifs
  · exact le_rfl
  · exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hCC (Real.sqrt_nonneg _))) (by positivity)

/-- A uniform geometric bound of the rates: `ε_h ≤ A q^h` with `q = d^{−1/4} < 1` (C-3 §3:
"`Σ_hε_h<∞`"). From `SCRP.rp_eps` at base `√d` and `ε = 1/2`. -/
lemma h2r_epsH_le {d : ℕ} (hd : 2 ≤ d) (C : ℝ) (h₀ : ℕ) :
    ∃ A q : ℝ, 0 ≤ A ∧ 0 ≤ q ∧ q < 1 ∧ ∀ h : ℕ, epsH d C h₀ h ≤ A * q ^ h := by
  have hd1 : (1 : ℝ) < Real.sqrt d := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast (show 1 < d by omega))
  obtain ⟨Ce, hCe, hexp⟩ := rp_eps (d := Real.sqrt d) (c := C) (ε := 1 / 2) hd1 (by norm_num)
  have hs1 : (1 : ℝ) < Real.sqrt (Real.sqrt d) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) hd1
  have hpow : ∀ h : ℕ,
      Real.sqrt d ^ ((1 / 2 : ℝ) * (h : ℝ)) = Real.sqrt (Real.sqrt d) ^ h := by
    intro h
    rw [Real.rpow_mul (Real.sqrt_nonneg _), ← Real.sqrt_eq_rpow, Real.rpow_natCast]
  have hss : Real.sqrt (Real.sqrt d) ^ 2 = Real.sqrt d := Real.sq_sqrt (Real.sqrt_nonneg _)
  generalize Real.sqrt (Real.sqrt d) = s at hs1 hpow hss
  have hs0 : 0 < s := lt_trans one_pos hs1
  have hq1 : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs1.le
  refine ⟨s ^ h₀ + Ce, s⁻¹, by positivity, by positivity, inv_lt_one_of_one_lt₀ hs1,
    fun h => ?_⟩
  unfold epsH
  split_ifs with hh
  · have h1 : (1 : ℝ) ≤ s ^ h₀ * s⁻¹ ^ h :=
      calc (1 : ℝ) = s ^ h₀ * s⁻¹ ^ h₀ := by
            rw [← mul_pow, mul_inv_cancel₀ hs0.ne', one_pow]
        _ ≤ s ^ h₀ * s⁻¹ ^ h :=
            mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) hq1 hh)
              (by positivity)
    calc (1 : ℝ) ≤ s ^ h₀ * s⁻¹ ^ h := h1
      _ ≤ (s ^ h₀ + Ce) * s⁻¹ ^ h :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · have hsd : (Real.sqrt d)⁻¹ = s⁻¹ ^ 2 := by rw [← hss, inv_pow]
    have hk : s * s⁻¹ ^ 2 = s⁻¹ := by field_simp
    calc Real.exp (C * Real.sqrt h) * (Real.sqrt d)⁻¹ ^ h
        ≤ (Ce * s ^ h) * (Real.sqrt d)⁻¹ ^ h := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [← hpow h]
          exact hexp h
      _ = Ce * s⁻¹ ^ h := by
          rw [hsd, mul_assoc, ← mul_pow, hk]
      _ ≤ (s ^ h₀ + Ce) * s⁻¹ ^ h :=
          mul_le_mul_of_nonneg_right (by have := pow_pos hs0 h₀; linarith) (by positivity)

/-- `Σ_{t<m} q^{l−t} ≤ 1/(1−q)` for `0 ≤ q < 1` and `m ≤ l+1`. -/
lemma h2r_geom_sum {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (l m : ℕ) (hm : m ≤ l + 1) :
    ∑ t ∈ range m, q ^ (l - t) ≤ 1 / (1 - q) := by
  rw [← sum_range_reflect (fun t => q ^ (l - t)) m]
  calc ∑ j ∈ range m, q ^ (l - (m - 1 - j)) ≤ ∑ j ∈ range m, q ^ j := by
        apply sum_le_sum
        intro j hj
        rw [mem_range] at hj
        exact pow_le_pow_of_le_one hq0 hq1.le (by omega)
    _ ≤ 1 / (1 - q) := by
        simpa using geom_sum_Ico_le_of_lt_one (m := 0) (n := m) hq0 hq1

/-- The rate sum of C-3 Lemma B is bounded uniformly in the observation level
(C-3 §3: "`Σ_hε_h<∞`"). -/
lemma h2r_sum_epsH_le {d : ℕ} (hd : 2 ≤ d) (C : ℝ) (h₀ : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ l : ℕ, ∑ t ∈ range (l - h₀ + 1), epsH d C h₀ (l - t) ≤ M := by
  obtain ⟨A, q, hA, hq0, hq1, hepsq⟩ := h2r_epsH_le hd C h₀
  have hq : 0 < 1 - q := by linarith
  refine ⟨A * (1 / (1 - q)), mul_nonneg hA (by positivity), fun l => ?_⟩
  calc ∑ t ∈ range (l - h₀ + 1), epsH d C h₀ (l - t)
      ≤ ∑ t ∈ range (l - h₀ + 1), A * q ^ (l - t) := sum_le_sum fun t _ => hepsq _
    _ = A * ∑ t ∈ range (l - h₀ + 1), q ^ (l - t) := by rw [mul_sum]
    _ ≤ A * (1 / (1 - q)) :=
        mul_le_mul_of_nonneg_left (h2r_geom_sum hq0 hq1 l _ (by omega)) hA

/-- The exponent of each term of C-3 Lemma B is at most the exponent of Corollary R
(C-3 §3: "`θ^B≤θ^∞`"). -/
lemma h2r_exp_le {α : Type*} [Fintype α] [DecidableEq α] (d : ℕ) (S : Finset (List α))
    (lam : List α → ℝ) (l : ℕ) {β : Finset (List α)} (hβ : β ⊆ level S l) (s : List α)
    {K : ℝ} (hK : 0 ≤ K) {t : ℕ} (ht : t ≤ l) :
    K * ∑ t' ∈ range t, thetaB d S lam l β (s.take t') +
        K * ∑ t' ∈ Ioo t l, thetaInf d S lam l (s.take t') ≤
      K * ∑ t' ∈ range l, thetaInf d S lam l (s.take t') := by
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ hK
  calc ∑ t' ∈ range t, thetaB d S lam l β (s.take t') +
          ∑ t' ∈ Ioo t l, thetaInf d S lam l (s.take t')
      ≤ ∑ t' ∈ range t, thetaInf d S lam l (s.take t') +
          ∑ t' ∈ Ioo t l, thetaInf d S lam l (s.take t') := by
        exact add_le_add (sum_le_sum fun t' _ => thetaB_le_thetaInf d S lam l hβ _) le_rfl
    _ = ∑ t' ∈ range t ∪ Ioo t l, thetaInf d S lam l (s.take t') := by
        rw [sum_union]
        exact disjoint_left.2 fun x hx hx' => by
          simp only [mem_range, mem_Ioo] at hx hx'
          omega
    _ ≤ ∑ t' ∈ range l, thetaInf d S lam l (s.take t') := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro x hx
          simp only [mem_union, mem_range, mem_Ioo] at hx ⊢
          omega
        · intro x _ _
          exact thetaInf_nonneg d S lam l _

/-- **(H2) with C-3 Corollary R** (node `h2r`; verbatim restatement of the frozen statement), from
the frozen statement `h2u` (hypothesis `H_h2u`). C-3 §2: "**Corollary R (the 'rough bound').**
`|a_s|≤Cd^{−l}exp(KΣ_{t<l}θ^∞(v_t))`"; C-3 §3: "**Corollary R.** `θ^B≤θ^∞` and `Σ_hε_h<∞`. ∎";
CORRECTIONS R-G17: "State as lemmas the pointwise 'rough bound' and 'main product × tests' bounds
for the (H2)/(H9) coefficients." The family of `h2u` (identity, loss-free `ℓ^b` bound, Lemma B)
also satisfies the rough bound. -/
theorem h2r
    (H_h2u : ∀ {d : ℕ}, 2 ≤ d → ∀ {lamLo : ℝ}, 0 < lamLo →
      ∃ ρ : ℝ, 2 < ρ ∧ ∀ b : ℝ, 2 ≤ b → b ≤ ρ → ∃ (h₀ : ℕ) (C K : ℝ), 0 ≤ C ∧ 0 ≤ K ∧
        ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ),
          HeatTree d lamLo S lam → ∀ l : ℕ, ∃ a : List α → Finset (List α) → ℝ,
            (∀ β ⊆ level S l, condLev S lam l (fun J => ind [] J - occMsg S lam []) β =
              ∑ s ∈ level S l, a s (β.erase s) * condLev S lam l (Ysh S lam s) β) ∧
            (∀ β ⊆ level S l, ∑ s ∈ level S l,
              ((d : ℝ)⁻¹) ^ l * |(d : ℝ) ^ l * a s (β.erase s)| ^ b ≤ C) ∧
            (∀ β ⊆ level S l, ∀ s ∈ level S l, |a s (β.erase s)| ≤ C * ((d : ℝ)⁻¹) ^ l *
              ∑ t ∈ range (l - h₀ + 1), epsH d C h₀ (l - t) *
                Real.exp (K * ∑ t' ∈ range t, thetaB d S lam l β (s.take t') +
                  K * ∑ t' ∈ Ioo t l, thetaInf d S lam l (s.take t'))))
    {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) :
    ∃ ρ : ℝ, 2 < ρ ∧ ∀ b : ℝ, 2 ≤ b → b ≤ ρ → ∃ (h₀ : ℕ) (C K : ℝ), 0 ≤ C ∧ 0 ≤ K ∧
      ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ),
        HeatTree d lamLo S lam → ∀ l : ℕ, ∃ a : List α → Finset (List α) → ℝ,
          (∀ β ⊆ level S l, condLev S lam l (fun J => ind [] J - occMsg S lam []) β =
            ∑ s ∈ level S l, a s (β.erase s) * condLev S lam l (Ysh S lam s) β) ∧
          (∀ β ⊆ level S l, ∑ s ∈ level S l,
            ((d : ℝ)⁻¹) ^ l * |(d : ℝ) ^ l * a s (β.erase s)| ^ b ≤ C) ∧
          (∀ β ⊆ level S l, ∀ s ∈ level S l, |a s (β.erase s)| ≤ C * ((d : ℝ)⁻¹) ^ l *
            ∑ t ∈ range (l - h₀ + 1), epsH d C h₀ (l - t) *
              Real.exp (K * ∑ t' ∈ range t, thetaB d S lam l β (s.take t') +
                K * ∑ t' ∈ Ioo t l, thetaInf d S lam l (s.take t'))) ∧
          (∀ β ⊆ level S l, ∀ s ∈ level S l, |a s (β.erase s)| ≤ C * ((d : ℝ)⁻¹) ^ l *
            Real.exp (K * ∑ t ∈ range l, thetaInf d S lam l (s.take t))) := by
  obtain ⟨ρ, hρ, H⟩ := H_h2u hd hlo
  refine ⟨ρ, hρ, fun b hb hbρ => ?_⟩
  obtain ⟨h₀, C, K, hC, hK, HC⟩ := H b hb hbρ
  obtain ⟨M, hM, hsum⟩ := h2r_sum_epsH_le hd C h₀
  have hCC : C ≤ C * (1 + M) := le_mul_of_one_le_right hC (by linarith)
  refine ⟨h₀, C * (1 + M), K, mul_nonneg hC (by linarith), hK, fun α _ _ S lam hT l => ?_⟩
  obtain ⟨a, hid, hlev, hB⟩ := HC α S lam hT l
  refine ⟨a, hid, fun β hβ => (hlev β hβ).trans hCC, fun β hβ s hs => ?_,
    fun β hβ s hs => ?_⟩
  · -- C-3 Lemma B with the enlarged constant: `epsH` is monotone in its constant.
    refine (hB β hβ s hs).trans ?_
    apply mul_le_mul (mul_le_mul_of_nonneg_right hCC (by positivity)) _
      (sum_nonneg fun t _ => mul_nonneg (h2r_epsH_nonneg d C h₀ _) (Real.exp_pos _).le)
      (mul_nonneg (mul_nonneg hC (by linarith)) (by positivity))
    exact sum_le_sum fun t _ =>
      mul_le_mul_of_nonneg_right (h2r_epsH_mono d hCC h₀ _) (Real.exp_pos _).le
  · -- C-3 Corollary R: `θ^B ≤ θ^∞` and `Σ_h ε_h < ∞`.
    have hx : 0 ≤ ((d : ℝ)⁻¹) ^ l * Real.exp (K * ∑ t ∈ range l, thetaInf d S lam l (s.take t)) :=
      by positivity
    calc |a s (β.erase s)|
        ≤ C * ((d : ℝ)⁻¹) ^ l * ∑ t ∈ range (l - h₀ + 1), epsH d C h₀ (l - t) *
            Real.exp (K * ∑ t' ∈ range t, thetaB d S lam l β (s.take t') +
              K * ∑ t' ∈ Ioo t l, thetaInf d S lam l (s.take t')) := hB β hβ s hs
      _ ≤ C * ((d : ℝ)⁻¹) ^ l * ∑ t ∈ range (l - h₀ + 1), epsH d C h₀ (l - t) *
            Real.exp (K * ∑ t ∈ range l, thetaInf d S lam l (s.take t)) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC (by positivity))
          apply sum_le_sum
          intro t ht
          rw [mem_range] at ht
          exact mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.2 (h2r_exp_le d S lam l hβ s hK (by omega)))
            (h2r_epsH_nonneg d C h₀ _)
      _ = (C * (∑ t ∈ range (l - h₀ + 1), epsH d C h₀ (l - t))) *
            (((d : ℝ)⁻¹) ^ l * Real.exp (K * ∑ t ∈ range l, thetaInf d S lam l (s.take t))) := by
          rw [← sum_mul]
          ring
      _ ≤ (C * (1 + M)) *
            (((d : ℝ)⁻¹) ^ l * Real.exp (K * ∑ t ∈ range l, thetaInf d S lam l (s.take t))) := by
          apply mul_le_mul_of_nonneg_right _ hx
          have := mul_le_mul_of_nonneg_left (hsum l) hC
          nlinarith
      _ = C * (1 + M) * ((d : ℝ)⁻¹) ^ l *
            Real.exp (K * ∑ t ∈ range l, thetaInf d S lam l (s.take t)) := by ring

end CritFPTAS.SCHeat.N

namespace CritFPTAS.SCHeat

open CritFPTAS CritFPTAS.SCAng CritFPTAS.SCRP CritFPTAS.SCAn.Poisson

/-- **(H2) with C-3 Corollary R**, the name requested by the planning workflow: the same statement
as `N.h2r` (the implication from the frozen `h2u` to the frozen `h2r`). -/
theorem h2r_proof
    (H_h2u : ∀ {d : ℕ}, 2 ≤ d → ∀ {lamLo : ℝ}, 0 < lamLo →
      ∃ ρ : ℝ, 2 < ρ ∧ ∀ b : ℝ, 2 ≤ b → b ≤ ρ → ∃ (h₀ : ℕ) (C K : ℝ), 0 ≤ C ∧ 0 ≤ K ∧
        ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ),
          HeatTree d lamLo S lam → ∀ l : ℕ, ∃ a : List α → Finset (List α) → ℝ,
            (∀ β ⊆ level S l, condLev S lam l (fun J => ind [] J - occMsg S lam []) β =
              ∑ s ∈ level S l, a s (β.erase s) * condLev S lam l (Ysh S lam s) β) ∧
            (∀ β ⊆ level S l, ∑ s ∈ level S l,
              ((d : ℝ)⁻¹) ^ l * |(d : ℝ) ^ l * a s (β.erase s)| ^ b ≤ C) ∧
            (∀ β ⊆ level S l, ∀ s ∈ level S l, |a s (β.erase s)| ≤ C * ((d : ℝ)⁻¹) ^ l *
              ∑ t ∈ range (l - h₀ + 1), epsH d C h₀ (l - t) *
                Real.exp (K * ∑ t' ∈ range t, thetaB d S lam l β (s.take t') +
                  K * ∑ t' ∈ Ioo t l, thetaInf d S lam l (s.take t'))))
    {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) :
    ∃ ρ : ℝ, 2 < ρ ∧ ∀ b : ℝ, 2 ≤ b → b ≤ ρ → ∃ (h₀ : ℕ) (C K : ℝ), 0 ≤ C ∧ 0 ≤ K ∧
      ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ),
        HeatTree d lamLo S lam → ∀ l : ℕ, ∃ a : List α → Finset (List α) → ℝ,
          (∀ β ⊆ level S l, condLev S lam l (fun J => ind [] J - occMsg S lam []) β =
            ∑ s ∈ level S l, a s (β.erase s) * condLev S lam l (Ysh S lam s) β) ∧
          (∀ β ⊆ level S l, ∑ s ∈ level S l,
            ((d : ℝ)⁻¹) ^ l * |(d : ℝ) ^ l * a s (β.erase s)| ^ b ≤ C) ∧
          (∀ β ⊆ level S l, ∀ s ∈ level S l, |a s (β.erase s)| ≤ C * ((d : ℝ)⁻¹) ^ l *
            ∑ t ∈ range (l - h₀ + 1), epsH d C h₀ (l - t) *
              Real.exp (K * ∑ t' ∈ range t, thetaB d S lam l β (s.take t') +
                K * ∑ t' ∈ Ioo t l, thetaInf d S lam l (s.take t'))) ∧
          (∀ β ⊆ level S l, ∀ s ∈ level S l, |a s (β.erase s)| ≤ C * ((d : ℝ)⁻¹) ^ l *
            Real.exp (K * ∑ t ∈ range l, thetaInf d S lam l (s.take t))) :=
  N.h2r H_h2u hd hlo

end CritFPTAS.SCHeat
