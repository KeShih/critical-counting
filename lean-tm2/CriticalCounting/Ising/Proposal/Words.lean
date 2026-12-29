import CriticalCounting.Ising.Proposal.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List

/-!
# The nonbacktracking proposal on the port expansion: word probabilities

This file formalizes the end of the second paragraph of Section 1.1 ("An exact reduction to a
subcubic graph") of *Critical Ising and Hard-Core Counting: compact self-contained proof*:

> ... At a loose initial vertex choose the first edge with probability `w(f)h(f)/3`. Along any
> specified word the `h`'s telescope; starting from a dart the word probability is its weight times
> a ratio in `[1/d, d]`, and from a loose root the factor is in `[1/(3d), 1/3]`. Moreover a
> specified complete transit from one external arrival to the next costs exactly `1/d`.

The definitions of darts, `w`, `h`, the proposal `P` (`proposal`) and the loose-root law
(`rootLaw`) are in `CriticalCounting.Ising.Proposal.Basic`; `d = Δ - 1`.

## Definitions

* `IsWord U e fs`: the list `fs = [f₁, …, f_k]` continues the dart `e` by present forward
  nonbacktracking steps in the residual `U` (`Step U e f₁`, `Step U f₁ f₂`, …).
* `wordProb U e fs = P(e, f₁) P(f₁, f₂) ⋯ P(f_{k-1}, f_k)`: the probability that the proposal
  started from the dart `e` follows the specified word `fs`.
* `IsRootWord U x fs` and `rootWordProb U x fs = rootLaw(x, f₁) P(f₁, f₂) ⋯`: the same from a loose
  root port `x`.
* `wordWeight fs = ∏ w(f_i)`, the weight of the word.
* `IsExt f`: `f` runs along an external edge.

## Main results

* `wordProb_eq` (**telescoping**): for a valid word,
  `wordProb U e fs = wordWeight fs · h(f_k)/h(e)` (with `f_k = e` for the empty word).
* `wordProb_ratio`, `wordProb_bounds`: the ratio `h(f_k)/h(e)` lies in `[1/d, d]`.
* `rootWordProb_eq`, `rootWordProb_ratio`: from a loose root,
  `rootWordProb U x (f₁ :: fs) = wordWeight (f₁ :: fs) · h(f_k)/3`, with factor in
  `[1/(3d), 1/3]`.
* `wordProb_ext_ext`: a valid word from an external arrival ending with an external dart has
  probability exactly its weight.
* `transit_eq` (**complete transit**): a specified valid word from an external arrival through
  internal darts `ms` to the next external exit `g` has probability exactly `1/d`.

## Deviations from the paper

* Only `2 ≤ Δ` (`d ≥ 1`) is assumed, instead of `Δ ≥ 3`.
* "Its weight" is read as the product of `w` over the darts of the word (not including the
  starting dart).  The statements are about specified words of present darts; for an invalid word
  (some step not a present forward nonbacktracking edge) the product of proposals is `0` and no
  identity is claimed.
* The loose-root statements are for nonempty words (the empty word has probability `1`, not a
  factor in `[1/(3d), 1/3]`).
* The transit identity holds for any valid word of the stated shape; validity forces the internal
  run `ms` to be a monotone run along the port path, but this is not needed and not stated.
* No injectivity of `endPort` is needed in this file (it is only used for the row bound).
-/

noncomputable section

namespace CriticalCounting.Ising.Proposal

open WeightedMultigraph

variable {V E : Type*} {Δ : ℕ}

/-! ### Ratios of `h` -/

/-- **The ratio `h(a)/h(b)` lies in `[1/d, d]`.** -/
theorem h_ratio_mem (hΔ : 2 ≤ Δ) (a b : XDart V E Δ) :
    1 / dR Δ ≤ h a / h b ∧ h a / h b ≤ dR Δ := by
  have ha := h_pos hΔ a
  have hb := h_pos hΔ b
  have hd := dR_pos hΔ
  constructor
  · calc 1 / dR Δ ≤ h a := inv_le_h hΔ a
      _ ≤ h a / h b := by
        rw [le_div_iff₀ hb]
        exact mul_le_of_le_one_right ha.le (h_le_one hΔ b)
  · rw [div_le_iff₀ hb]
    have h1 : 1 ≤ dR Δ * h b := by
      have := inv_le_h hΔ b
      rw [div_le_iff₀ hd] at this
      linarith
    linarith [h_le_one hΔ a]

/-! ### Words started from a dart -/

/-- The weight of a word: the product of `w` over its darts. -/
def wordWeight (fs : List (XDart V E Δ)) : ℝ := (fs.map w).prod

lemma wordWeight_nonneg (hΔ : 2 ≤ Δ) (fs : List (XDart V E Δ)) : 0 ≤ wordWeight fs := by
  unfold wordWeight
  refine List.prod_nonneg fun a ha => ?_
  obtain ⟨f, -, rfl⟩ := List.mem_map.mp ha
  exact (w_pos hΔ f).le

variable (H : WeightedMultigraph V E) (pf ps : E → Fin Δ)

/-- `IsWord U e fs`: the word `fs` continues the dart `e` by present forward nonbacktracking steps
in the residual `U`. -/
def IsWord (U : Finset (V × Fin Δ)) : XDart V E Δ → List (XDart V E Δ) → Prop
  | _, [] => True
  | e, f :: fs => Step H pf ps U e f ∧ IsWord U f fs

/-- The probability that the proposal started from the dart `e` follows the word `fs`. -/
def wordProb (U : Finset (V × Fin Δ)) : XDart V E Δ → List (XDart V E Δ) → ℝ
  | _, [] => 1
  | e, f :: fs => proposal H pf ps U e f * wordProb U f fs

/-- **Telescoping.** Along a specified word the `h`'s telescope: the word probability is the
word's weight times `h(last)/h(first)`. -/
theorem wordProb_eq (hΔ : 2 ≤ Δ) (U : Finset (V × Fin Δ)) :
    ∀ (e : XDart V E Δ) (fs : List (XDart V E Δ)), IsWord H pf ps U e fs →
      wordProb H pf ps U e fs =
        wordWeight fs * (h ((e :: fs).getLast (List.cons_ne_nil e fs)) / h e)
  | e, [], _ => by
    simp [wordProb, wordWeight, div_self (h_pos hΔ e).ne']
  | e, f :: fs, hw => by
    obtain ⟨hs, hw⟩ := hw
    rw [wordProb, wordProb_eq hΔ U f fs hw, proposal, if_pos hs, wordWeight, wordWeight,
      List.map_cons, List.prod_cons, List.getLast_cons_cons]
    have he := (h_pos hΔ e).ne'
    have hf := (h_pos hΔ f).ne'
    field_simp

/-- **Word probability from a dart.** It is the word's weight times a ratio in `[1/d, d]`. -/
theorem wordProb_ratio (hΔ : 2 ≤ Δ) (U : Finset (V × Fin Δ)) (e : XDart V E Δ)
    (fs : List (XDart V E Δ)) (hw : IsWord H pf ps U e fs) :
    ∃ r, 1 / dR Δ ≤ r ∧ r ≤ dR Δ ∧ wordProb H pf ps U e fs = wordWeight fs * r :=
  ⟨_, (h_ratio_mem hΔ _ e).1, (h_ratio_mem hΔ _ e).2, wordProb_eq H pf ps hΔ U e fs hw⟩

/-- The same, as two-sided bounds: `w(fs)/d ≤ P(word) ≤ d · w(fs)`. -/
theorem wordProb_bounds (hΔ : 2 ≤ Δ) (U : Finset (V × Fin Δ)) (e : XDart V E Δ)
    (fs : List (XDart V E Δ)) (hw : IsWord H pf ps U e fs) :
    wordWeight fs / dR Δ ≤ wordProb H pf ps U e fs ∧
      wordProb H pf ps U e fs ≤ dR Δ * wordWeight fs := by
  obtain ⟨r, hr1, hr2, hr⟩ := wordProb_ratio H pf ps hΔ U e fs hw
  have hW := wordWeight_nonneg hΔ fs
  rw [hr]
  constructor
  · calc wordWeight fs / dR Δ = wordWeight fs * (1 / dR Δ) := by ring
      _ ≤ wordWeight fs * r := mul_le_mul_of_nonneg_left hr1 hW
  · rw [mul_comm (dR Δ)]
    exact mul_le_mul_of_nonneg_left hr2 hW

/-! ### Words started from a loose root -/

/-- `IsRootWord U x fs`: the word `fs` starts with a present dart leaving the loose root port `x`
and continues by present forward nonbacktracking steps in `U`. -/
def IsRootWord (U : Finset (V × Fin Δ)) (x : V × Fin Δ) : List (XDart V E Δ) → Prop
  | [] => True
  | f :: fs => (dartTail (H.expand Δ pf ps) f = x ∧ Present H pf ps U f) ∧ IsWord H pf ps U f fs

/-- The probability that the walk started at the loose root port `x` (first step by `rootLaw`,
then by the proposal) follows the word `fs`. -/
def rootWordProb (U : Finset (V × Fin Δ)) (x : V × Fin Δ) : List (XDart V E Δ) → ℝ
  | [] => 1
  | f :: fs => rootLaw H pf ps U x f * wordProb H pf ps U f fs

/-- **Telescoping from a loose root.** The word probability is the word's weight times
`h(last)/3`. -/
theorem rootWordProb_eq (hΔ : 2 ≤ Δ) (U : Finset (V × Fin Δ)) (x : V × Fin Δ)
    (f : XDart V E Δ) (fs : List (XDart V E Δ)) (hw : IsRootWord H pf ps U x (f :: fs)) :
    rootWordProb H pf ps U x (f :: fs) =
      wordWeight (f :: fs) * (h ((f :: fs).getLast (List.cons_ne_nil f fs)) / 3) := by
  obtain ⟨hroot, hw⟩ := hw
  rw [rootWordProb, wordProb_eq H pf ps hΔ U f fs hw, rootLaw, if_pos hroot, wordWeight,
    wordWeight, List.map_cons, List.prod_cons]
  have hf := (h_pos hΔ f).ne'
  field_simp

/-- **Word probability from a loose root.** It is the word's weight times a factor in
`[1/(3d), 1/3]`. -/
theorem rootWordProb_ratio (hΔ : 2 ≤ Δ) (U : Finset (V × Fin Δ)) (x : V × Fin Δ)
    (f : XDart V E Δ) (fs : List (XDart V E Δ)) (hw : IsRootWord H pf ps U x (f :: fs)) :
    ∃ r, 1 / (3 * dR Δ) ≤ r ∧ r ≤ 1 / 3 ∧
      rootWordProb H pf ps U x (f :: fs) = wordWeight (f :: fs) * r := by
  refine ⟨_, ?_, ?_, rootWordProb_eq H pf ps hΔ U x f fs hw⟩
  · have := inv_le_h hΔ ((f :: fs).getLast (List.cons_ne_nil f fs))
    calc 1 / (3 * dR Δ) = (1 / dR Δ) / 3 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right this (by norm_num)
  · have := h_le_one hΔ ((f :: fs).getLast (List.cons_ne_nil f fs))
    exact div_le_div_of_nonneg_right this (by norm_num)

/-! ### Complete transits -/

/-- A dart is external if it runs along an external edge of the expansion. -/
def IsExt (f : XDart V E Δ) : Prop := f.1.isRight = true

omit H pf ps in
lemma h_of_isExt {f : XDart V E Δ} (hf : IsExt f) : h f = 1 := by
  obtain ⟨p | e, b⟩ := f
  · simp [IsExt] at hf
  · cases b <;> rfl

omit H pf ps in
lemma w_of_isExt {f : XDart V E Δ} (hf : IsExt f) : w f = 1 / dR Δ := by
  obtain ⟨p | e, b⟩ := f
  · simp [IsExt] at hf
  · rfl

omit H pf ps in
lemma w_of_not_isExt {f : XDart V E Δ} (hf : ¬ IsExt f) : w f = 1 := by
  obtain ⟨p | e, b⟩ := f
  · rfl
  · simp [IsExt] at hf

/-- A specified word from an external arrival that ends with an external exit has probability
exactly its weight (`h = 1` at both ends). -/
theorem wordProb_ext_ext (hΔ : 2 ≤ Δ) (U : Finset (V × Fin Δ)) (e : XDart V E Δ)
    (fs : List (XDart V E Δ)) (he : IsExt e)
    (hlast : IsExt ((e :: fs).getLast (List.cons_ne_nil e fs)))
    (hw : IsWord H pf ps U e fs) : wordProb H pf ps U e fs = wordWeight fs := by
  rw [wordProb_eq H pf ps hΔ U e fs hw, h_of_isExt hlast, h_of_isExt he, div_one, mul_one]

/-- **Complete transit (Section 1.1).** A specified complete transit — from an external arrival
`e`, through a run `ms` of internal darts, to the next external exit `g` — has probability exactly
`1/d`. -/
theorem transit_eq (hΔ : 2 ≤ Δ) (U : Finset (V × Fin Δ)) (e : XDart V E Δ) (he : IsExt e)
    (ms : List (XDart V E Δ)) (hms : ∀ m ∈ ms, ¬ IsExt m) (g : XDart V E Δ) (hg : IsExt g)
    (hw : IsWord H pf ps U e (ms ++ [g])) : wordProb H pf ps U e (ms ++ [g]) = 1 / dR Δ := by
  have hlast : (e :: (ms ++ [g])).getLast (List.cons_ne_nil e _) = g := by simp
  rw [wordProb_ext_ext H pf ps hΔ U e _ he (by rw [hlast]; exact hg) hw, wordWeight, List.map_append,
    List.prod_append, List.map_singleton, List.prod_singleton, w_of_isExt hg]
  have : (ms.map w).prod = 1 := by
    refine List.prod_eq_one fun a ha => ?_
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ha
    exact w_of_not_isExt (hms m hm)
  rw [this, one_mul]

end CriticalCounting.Ising.Proposal
