import CriticalCounting.Walks.Prop31.Predict.Filtration
import Mathlib.Logic.Equiv.Basic
import Mathlib.Analysis.RCLike.Basic

/-!
# The raw word space with the prefix filtration; martingale differences (walks paper §9.2)

Paper (*Critical Ising and hard-core counting by compressing walks*, §9.2):

> The centered corrected summands are martingale differences of norm `O(M_t)`.

Blueprint B4, "Probability space for B4.2.9–B4.2.11": `Ω_j := Word d ℓ_j` with the raw weight
`d^{−ℓ_j}` (uniform slots), filtration `ℱ_t` = slots `j_0..j_{t−1}`. B4.2.10 *Use*:
`ξ_t := s̃_t(j_t)u − E_j s̃_t(j)u` for ordinary `t`; "under the raw law `j_t` is uniform given
`ℱ_t`, which is all that is used".

## Contents

* `wordFilt d T hd`: `Fin T → Fin d` (definitionally `Walks.HardCore.Word d T`) with the uniform
  weight `d^{−T}` and `same t w w'` iff `w` and `w'` agree on the letters `0, …, t − 1`.
* `sum_fiber_eq`, `nsmul_sum_fiber`: an `ℱ_t`-measurable function has the same sum on each fiber
  `{w_t = a}`; the fibers carry `1/d` of the total (the letter `t` is uniform given `ℱ_t`).
* `density_transfer`: an event's mass under a law of density `≤ D` w.r.t. the raw law is
  `≤ D ·` its raw mass (the only way the actual word law enters, B4.2.8 "Density").
* `IsMartDiff 𝕜 F t ξ`: `ξ` is `ℱ_{t+1}`-measurable with `E[g ξ] = 0` for `ℱ_t`-measurable real `g`
  (vector-valued, any `𝕜`-module, `𝕜 = ℝ` or `ℂ`).
* `IsMartDiff.smul_meas`: `ℱ_t`-measurable real multiples (e.g. `1[t ordinary]·ξ_t`) stay
  martingale differences; `isMartDiff_zero`.
* `word_isMartDiff`: on the raw word space, `ξ(w) = φ_{w_t}(w) − (1/d) Σ_j φ_j(w)` with every `φ_j`
  `ℱ_t`-measurable is a martingale difference at time `t`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Predict

/-- The raw word space `Fin T → Fin d`, uniform weights, prefix filtration. -/
def wordFilt (d T : ℕ) (hd : 0 < d) : FinFilt (Fin T → Fin d) where
  p _ := ((d : ℝ)⁻¹) ^ T
  p_pos _ := by have : (0 : ℝ) < d := by exact_mod_cast hd
                positivity
  sum_p := by
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [← mul_pow, mul_inv_cancel₀ (by exact_mod_cast hd.ne'), one_pow]
  same t w w' := ∀ i : Fin T, (i : ℕ) < t → w i = w' i
  same_refl _ _ _ _ := rfl
  same_symm _ _ _ h i hi := (h i hi).symm
  same_trans _ _ _ _ h h' i hi := (h i hi).trans (h' i hi)
  same_mono _ _ _ _ hst h i hi := h i (lt_of_lt_of_le hi hst)

variable {d T : ℕ} (hd : 0 < d)

lemma wordFilt_p (w : Fin T → Fin d) : (wordFilt d T hd).p w = ((d : ℝ)⁻¹) ^ T := rfl

lemma wordFilt_same {t : ℕ} {w w' : Fin T → Fin d} :
    (wordFilt d T hd).same t w w' ↔ ∀ i : Fin T, (i : ℕ) < t → w i = w' i := Iff.rfl

/-- The swap of two letter values at position `i`. -/
def slotSwap (i : Fin T) (a b : Fin d) (w : Fin T → Fin d) : Fin T → Fin d :=
  Function.update w i (Equiv.swap a b (w i))

lemma slotSwap_apply_self (i : Fin T) (a b : Fin d) (w : Fin T → Fin d) :
    slotSwap i a b w i = Equiv.swap a b (w i) := Function.update_self _ _ _

lemma slotSwap_invol (i : Fin T) (a b : Fin d) : Function.Involutive (slotSwap i a b) := by
  intro w
  unfold slotSwap
  rw [Function.update_self, Equiv.swap_apply_self, Function.update_idem, Function.update_eq_self]

lemma same_slotSwap (i : Fin T) (a b : Fin d) (w : Fin T → Fin d) :
    (wordFilt d T hd).same i w (slotSwap i a b w) := by
  intro i' hi'
  unfold slotSwap
  rw [Function.update_of_ne (fun h => by rw [h] at hi'; exact lt_irrefl _ hi')]

/-- All fibers `{w_i = a}` of an `ℱ_i`-measurable function have the same sum. -/
lemma sum_fiber_eq {M : Type*} [AddCommMonoid M] (i : Fin T) {f : (Fin T → Fin d) → M}
    (hf : (wordFilt d T hd).Meas i f) (a b : Fin d) :
    ∑ w, (if w i = a then f w else 0) = ∑ w, (if w i = b then f w else 0) := by
  refine Fintype.sum_bijective (slotSwap i a b) (slotSwap_invol i a b).bijective _ _ fun w => ?_
  have hfw : f (slotSwap i a b w) = f w := (hf w _ (same_slotSwap hd i a b w)).symm
  have hiff : slotSwap i a b w i = b ↔ w i = a := by
    rw [slotSwap_apply_self, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
  by_cases h : w i = a
  · rw [if_pos h, if_pos (hiff.2 h), hfw]
  · rw [if_neg h, if_neg (fun h' => h (hiff.1 h'))]

/-- Each fiber `{w_i = a}` carries `1/d` of the total: `d • Σ_{w_i = a} f = Σ f`. -/
lemma nsmul_sum_fiber {M : Type*} [AddCommMonoid M] (i : Fin T) {f : (Fin T → Fin d) → M}
    (hf : (wordFilt d T hd).Meas i f) (a : Fin d) :
    d • ∑ w, (if w i = a then f w else 0) = ∑ w, f w := by
  have h1 : ∑ w, f w = ∑ w, ∑ b : Fin d, (if w i = b then f w else 0) :=
    sum_congr rfl fun w _ => by rw [sum_ite_eq univ (w i) (fun _ => f w), if_pos (mem_univ _)]
  rw [h1, sum_comm]
  simp_rw [← sum_fiber_eq hd i hf a]
  rw [sum_const, card_univ, Fintype.card_fin]

open Classical in
/-- **Density transfer** (blueprint B4.2.8 "Density (R2)"): if a word law `ρ` has density at most
`D` with respect to the raw law (`ρ(w) ≤ D d^{−T}`, the paper's O4(ii) with `D = e^{2L²}`), then the
`ρ`-mass of any event is at most `D` times its raw mass. -/
lemma density_transfer (ρ : (Fin T → Fin d) → ℝ) {D : ℝ}
    (hρ : ∀ w, ρ w ≤ D * ((d : ℝ)⁻¹) ^ T) (A : (Fin T → Fin d) → Prop) :
    ∑ w, (if A w then ρ w else 0) ≤ D * (wordFilt d T hd).prob A := by
  unfold FinFilt.prob
  rw [mul_sum]
  refine sum_le_sum fun w _ => ?_
  split_ifs
  · exact hρ w
  · simp

/-! ### Martingale differences -/

variable (𝕜 : Type*) [RCLike 𝕜] {Ω : Type*} [Fintype Ω] {E : Type*} [AddCommGroup E]
  [Module 𝕜 E]

/-- `ξ` is a martingale difference at time `t`: `ℱ_{t+1}`-measurable, and `E[g ξ] = 0` for every
`ℱ_t`-measurable real `g`. -/
def IsMartDiff (F : FinFilt Ω) (t : ℕ) (ξ : Ω → E) : Prop :=
  F.Meas (t + 1) ξ ∧ ∀ g : Ω → ℝ, F.Meas t g → ∑ ω, ((F.p ω * g ω : ℝ) : 𝕜) • ξ ω = 0

variable {𝕜}

/-- An `ℱ_t`-measurable real multiple of a martingale difference is a martingale difference
(e.g. `1[t ordinary] · ξ_t`). -/
lemma IsMartDiff.smul_meas {F : FinFilt Ω} {t : ℕ} {ξ : Ω → E} (hξ : IsMartDiff 𝕜 F t ξ)
    {h : Ω → ℝ} (hh : F.Meas t h) : IsMartDiff 𝕜 F t (fun ω => ((h ω : ℝ) : 𝕜) • ξ ω) := by
  refine ⟨(hh.mono (Nat.le_succ t)).comp₂ hξ.1 (fun a b => ((a : ℝ) : 𝕜) • b), fun g hg => ?_⟩
  have := hξ.2 (fun ω => g ω * h ω) (hg.mul hh)
  rw [← this]
  refine sum_congr rfl fun ω _ => ?_
  rw [smul_smul, ← RCLike.ofReal_mul]
  congr 2
  ring

/-- `0` is a martingale difference. -/
lemma isMartDiff_zero (F : FinFilt Ω) (t : ℕ) : IsMartDiff 𝕜 F t (fun _ => (0 : E)) :=
  ⟨FinFilt.meas_const _ _, fun _ _ => by simp⟩

/-- **Martingale differences on the raw word space**: for `ℱ_t`-measurable `φ_j`
(`j ∈ Fin d`), `ξ(w) = φ_{w_t}(w) − (1/d) Σ_j φ_j(w)` is a martingale difference at time `t`. -/
theorem word_isMartDiff {t : ℕ} (ht : t < T) (φ : Fin d → (Fin T → Fin d) → E)
    (hφ : ∀ j, (wordFilt d T hd).Meas t (φ j)) :
    IsMartDiff 𝕜 (wordFilt d T hd) t
      (fun w => φ (w ⟨t, ht⟩) w - ((d : 𝕜)⁻¹) • ∑ j, φ j w) := by
  set i : Fin T := ⟨t, ht⟩
  have hd0 : (d : 𝕜) ≠ 0 := by exact_mod_cast hd.ne'
  constructor
  · intro w w' h
    have hi : w i = w' i := h i (by simp [i])
    simp only
    rw [hi, (hφ _).mono (Nat.le_succ t) w w' h]
    congr 2
    exact sum_congr rfl fun j _ => (hφ j).mono (Nat.le_succ t) w w' h
  · intro g hg
    set c : ℝ := ((d : ℝ)⁻¹) ^ T
    let ψ : Fin d → (Fin T → Fin d) → E := fun j w => ((g w : ℝ) : 𝕜) • φ j w
    have hψ : ∀ j, (wordFilt d T hd).Meas i (ψ j) := fun j =>
      fun w w' h => by simp only [ψ, hg w w' h, (hφ j) w w' h]
    have hfib : ∀ j, ∑ w, (if w i = j then ψ j w else 0) = ((d : 𝕜)⁻¹) • ∑ w, ψ j w := by
      intro j
      rw [← nsmul_sum_fiber hd i (hψ j) j, ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul,
        inv_mul_cancel₀ hd0, one_smul]
    have h1 : ∑ w, ((g w : ℝ) : 𝕜) • φ (w i) w = ∑ j, ((d : 𝕜)⁻¹) • ∑ w, ψ j w := by
      simp_rw [← hfib]
      rw [sum_comm]
      refine sum_congr rfl fun w _ => ?_
      rw [sum_ite_eq univ (w i) (fun j => ψ j w), if_pos (mem_univ _)]
    have h2 : ∑ w, ((g w : ℝ) : 𝕜) • (((d : 𝕜)⁻¹) • ∑ j, φ j w) =
        ∑ j, ((d : 𝕜)⁻¹) • ∑ w, ψ j w := by
      simp_rw [← smul_sum, smul_comm _ ((d : 𝕜)⁻¹), smul_sum]
      rw [sum_comm]
    calc ∑ w, (((wordFilt d T hd).p w * g w : ℝ) : 𝕜) •
          (φ (w i) w - ((d : 𝕜)⁻¹) • ∑ j, φ j w)
        = (c : 𝕜) • (∑ w, ((g w : ℝ) : 𝕜) • φ (w i) w -
            ∑ w, ((g w : ℝ) : 𝕜) • (((d : 𝕜)⁻¹) • ∑ j, φ j w)) := by
          rw [← sum_sub_distrib, smul_sum]
          refine sum_congr rfl fun w _ => ?_
          rw [wordFilt_p, RCLike.ofReal_mul, mul_smul, smul_sub]
      _ = 0 := by rw [h1, h2, sub_self, smul_zero]

end CriticalCounting.Walks.Prop31.Predict
