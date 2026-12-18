import CriticalCounting.Walks.Prop31.Lift.Phi
import CriticalCounting.Walks.Prop31.Lift.Ineq

/-!
# Walks Prop 3.1, lane L6: (eq:diag) ⇒ the perturbation bound, plus sign (blueprint B2 S6.6)

Paper (*Critical Ising and hard-core counting by compressing walks*, §6, tex 486–490):

> If for every fixed `T, χ_T` and `k ≤ s − |T|`
> `c_k² 𝔼 Σ_{|Q|=k, Q ∩ T = ∅} 𝔼_Q |∂_Q f(T)|² ≤ b_k²`,          (eq:diag)
> then `‖(f̃ − f)u‖ ≤ (Σ_k b_k)‖u‖` in the squared prefix norm. [...] Cauchy–Schwarz over the
> `binom(t,k)` terms and `binom(t,k)(c_t/c_{t−k})² = c_k²` give the lower blocks; the upper blocks
> are their adjoints.

Blueprint B2 S6.6 (EXPANDED): for a finite family `p ∈ 𝒫` with weights `P(p) ≥ 0` and
functions `f_p`, hypothesis (H)
`c_k² Σ_p P(p) Σ_{q : |T(q)| = k, T(q) ∩ T(a) = ∅} π(q) |∂_q f_p(a)|² ≤ b_k²`
for all `a ∈ 𝒜_s`, `1 ≤ k ≤ s − |T(a)|`, implies
`Σ_p P(p) ‖(f̃_p^σ − M_{f_p}) u‖² ≤ (Σ_{k=1}^s b_k)² ‖u‖²` for both signs.

## Form of (H) used here (`DiagH`)

Writing `a' = a ⊔ q` (`a ≼ a'`, `|a'| = |a| + k`, `π(a') = π(a) π(q)`), (H) reads
`c_k² Σ_p P(p) Σ_{a' ≽ a, |a'| = |a|+k} π(a') |mdiff f_p a a'|² ≤ b_k² π(a)`
(multiplied by `π(a) > 0`; equivalent).

This file: the plus sign, `diag_perturb_plus`. The minus sign is `PerturbM.lean`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Lift

open Asg

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
  [∀ j, DecidableEq (Ω j)] [∀ j, Fintype (Ω j)]

/-- Hypothesis (H) of B2 S6.6, i.e. the paper's (eq:diag), in division-free form. -/
def DiagH (ρ : ∀ j, Ω j → ℝ) (α : ℝ) (s : ℕ) {Pt : Type*} (Ps : Finset Pt) (P : Pt → ℝ)
    (f : Pt → Asg Ω → ℂ) (bk : ℕ → ℝ) : Prop :=
  ∀ a : Asg Ω, sz a ≤ s → ∀ k, 1 ≤ k → sz a + k ≤ s →
    cK α k ^ 2 * ∑ p ∈ Ps, P p * ∑ a' ∈ (sups a).filter (fun a' => sz a' = sz a + k),
      wt ρ a' * ‖mdiff (f p) a a'‖ ^ 2 ≤ bk k ^ 2 * wt ρ a

lemma nrm2_nonneg {ρ : ∀ j, Ω j → ℝ} (hρ : ∀ j ω, 0 < ρ j ω) (s : ℕ) (u : Asg Ω → ℂ) :
    0 ≤ nrm2 ρ s u :=
  sum_nonneg fun a _ => mul_nonneg (wt_pos hρ a).le (sq_nonneg _)

lemma sz_lt_of_sub_ne {a b : Asg Ω} (h : Sub b a) (hne : b ≠ a) : sz b < sz a := by
  by_contra h'
  exact hne (eq_of_sub_of_sz h (not_lt.mp h'))

/-- Super-assignments of `b` with exactly `k` more words, inside `𝒜_s`. -/
def upk (s k : ℕ) (b : Asg Ω) : Finset (Asg Ω) :=
  (sups b).filter fun a => sz a = sz b + k ∧ sz a ≤ s

/-- Exchange `Σ_{a ∈ 𝒜_s} Σ_{b ≼ a, |b|+k = |a|} = Σ_{b ∈ 𝒜_s} Σ_{a ∈ upk s k b}`. -/
lemma sum_swap_k {M : Type*} [AddCommMonoid M] (s k : ℕ) (G : Asg Ω → Asg Ω → M) :
    ∑ a ∈ As s, ∑ b ∈ (subs a).filter (fun b => sz b + k = sz a), G b a
      = ∑ b ∈ As s, ∑ a ∈ upk s k b, G b a := by
  refine sum_comm' fun a b => ?_
  simp only [mem_As, mem_filter, mem_subs, upk, mem_sups]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h2, by omega, h1⟩, by omega⟩
  · rintro ⟨⟨h1, h2, h3⟩, _⟩; exact ⟨h3, h1, by omega⟩

/-- (H) at an arbitrary `b ∈ 𝒜_s` and `k ≥ 1`, with the truncated upper set (empty if
`|b| + k > s`). -/
lemma DiagH.at {ρ : ∀ j, Ω j → ℝ} (hρ : ∀ j ω, 0 < ρ j ω) {α : ℝ} {s : ℕ} {Pt : Type*}
    {Ps : Finset Pt} {P : Pt → ℝ} {f : Pt → Asg Ω → ℂ} {bk : ℕ → ℝ}
    (H : DiagH ρ α s Ps P f bk) {a : Asg Ω} (ha : sz a ≤ s) {k : ℕ} (hk : 1 ≤ k) :
    cK α k ^ 2 * ∑ p ∈ Ps, P p * ∑ a' ∈ upk s k a, wt ρ a' * ‖mdiff (f p) a a'‖ ^ 2
      ≤ bk k ^ 2 * wt ρ a := by
  by_cases hs : sz a + k ≤ s
  · have e : upk s k a = (sups a).filter (fun a' => sz a' = sz a + k) := by
      ext a'; simp only [upk, mem_filter]
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, h2, by omega⟩
    rw [e]; exact H a ha k hk hs
  · have e : upk s k a = ∅ := by
      ext a'; simp only [upk, mem_filter, notMem_empty, iff_false, not_and]
      intro _ h; omega
    simp only [e, sum_empty, mul_zero, sum_const_zero]
    exact mul_nonneg (sq_nonneg _) (wt_pos hρ a).le

/-! ### Plus sign -/

/-- The `k`-th lower block row of `f̃⁺ − M_f`. -/
def NkP (α : ℝ) (f : Asg Ω → ℂ) (k : ℕ) (u : Asg Ω → ℂ) (a : Asg Ω) : ℂ :=
  ∑ b ∈ (subs a).filter (fun b => sz b + k = sz a),
    ((cK α (sz a) / cK α (sz b) : ℝ) : ℂ) * mdiff f b a * u b

lemma liftP_decomp {α : ℝ} (hα : 0 < α) (f u : Asg Ω → ℂ) {s : ℕ} {a : Asg Ω} (ha : sz a ≤ s) :
    liftP α f u a - mulF f u a = ∑ k ∈ Icc 1 s, NkP α f k u a := by
  rw [liftP_sub_mulF hα, ← sum_fiberwise_of_maps_to (g := fun b => sz a - sz b) (t := Icc 1 s)]
  · refine sum_congr rfl fun k hk => ?_
    rw [NkP]
    refine sum_congr ?_ fun _ _ => rfl
    ext b
    simp only [mem_filter, mem_erase, mem_subs, mem_Icc] at hk ⊢
    constructor
    · rintro ⟨⟨_, hb⟩, hk'⟩
      have := sz_le_of_sub hb
      exact ⟨hb, by omega⟩
    · rintro ⟨hb, hk'⟩
      refine ⟨⟨fun e => ?_, hb⟩, by omega⟩
      subst e; omega
  · intro b hb
    simp only [mem_erase, mem_subs] at hb
    have := sz_lt_of_sub_ne hb.2 hb.1
    simp only [mem_Icc]; omega

lemma norm_coef_sq (r : ℝ) (x y : ℂ) : ‖(r : ℂ) * x * y‖ ^ 2 = r ^ 2 * (‖x‖ ^ 2 * ‖y‖ ^ 2) := by
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]; ring

/-- Cauchy–Schwarz over the `C(t,k)` terms of a lower block row. -/
lemma norm_NkP_sq_le {α : ℝ} (hα : 0 < α) (f u : Asg Ω → ℂ) (k : ℕ) (a : Asg Ω) :
    ‖NkP α f k u a‖ ^ 2 ≤ cK α k ^ 2 *
      ∑ b ∈ (subs a).filter (fun b => sz b + k = sz a), ‖mdiff f b a‖ ^ 2 * ‖u b‖ ^ 2 := by
  by_cases hk : k ≤ sz a
  · refine (norm_sum_sq_le_card _ _).trans (le_of_eq ?_)
    rw [card_subs_sz a hk, mul_sum, mul_sum]
    refine sum_congr rfl fun b hb => ?_
    simp only [mem_filter] at hb
    have hb' : sz b = sz a - k := by omega
    rw [norm_coef_sq, hb']
    have key := choose_cK_sq hα hk
    have hc : cK α (sz a - k) ≠ 0 := (cK_pos hα _).ne'
    rw [div_pow]
    field_simp
    rw [key]; ring
  · have : (subs a).filter (fun b => sz b + k = sz a) = ∅ := by
      ext b; simp only [mem_filter, notMem_empty, iff_false, not_and]; intro _; omega
    simp [NkP, this]

/-- **B2 S6.6, plus sign**: (eq:diag) ⇒ `Σ_p P(p) ‖(f̃_p⁺ − M_{f_p}) u‖² ≤ (Σ_{k=1}^s b_k)² ‖u‖²`
on `ℋ_s`. -/
theorem diag_perturb_plus {ρ : ∀ j, Ω j → ℝ} (hρ : ∀ j ω, 0 < ρ j ω) {α : ℝ} (hα : 0 < α)
    {s : ℕ} {Pt : Type*} (Ps : Finset Pt) (P : Pt → ℝ) (hP : ∀ p ∈ Ps, 0 ≤ P p)
    (f : Pt → Asg Ω → ℂ) (bk : ℕ → ℝ) (hb : ∀ k, 0 ≤ bk k) (H : DiagH ρ α s Ps P f bk)
    (u : Asg Ω → ℂ) :
    ∑ p ∈ Ps, P p * nrm2 ρ s (fun a => liftP α (f p) u a - mulF (f p) u a)
      ≤ (∑ k ∈ Icc 1 s, bk k) ^ 2 * nrm2 ρ s u := by
  have e1 : ∑ p ∈ Ps, P p * nrm2 ρ s (fun a => liftP α (f p) u a - mulF (f p) u a)
      = ∑ i ∈ Ps ×ˢ As s, (P i.1 * wt ρ i.2) * ‖∑ k ∈ Icc 1 s, NkP α (f i.1) k u i.2‖ ^ 2 := by
    rw [sum_product]
    refine sum_congr rfl fun p _ => ?_
    rw [nrm2, mul_sum]
    refine sum_congr rfl fun a ha => ?_
    rw [liftP_decomp hα _ _ (mem_As.mp ha)]; ring
  rw [e1]
  refine minkowski_sq _ _ (fun i hi => ?_) _ _ bk (fun k _ => hb k) _ (nrm2_nonneg hρ s u)
    fun k hk => ?_
  · simp only [mem_product] at hi; exact mul_nonneg (hP _ hi.1) (wt_pos hρ _).le
  have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
  calc ∑ i ∈ Ps ×ˢ As s, P i.1 * wt ρ i.2 * ‖NkP α (f i.1) k u i.2‖ ^ 2
      ≤ ∑ i ∈ Ps ×ˢ As s, P i.1 * wt ρ i.2 * (cK α k ^ 2 *
          ∑ b ∈ (subs i.2).filter (fun b => sz b + k = sz i.2),
            ‖mdiff (f i.1) b i.2‖ ^ 2 * ‖u b‖ ^ 2) := by
        refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (norm_NkP_sq_le hα _ _ k _) ?_
        simp only [mem_product] at hi; exact mul_nonneg (hP _ hi.1) (wt_pos hρ _).le
    _ = ∑ p ∈ Ps, P p * cK α k ^ 2 * ∑ a ∈ As s,
          ∑ b ∈ (subs a).filter (fun b => sz b + k = sz a),
            wt ρ a * ‖mdiff (f p) b a‖ ^ 2 * ‖u b‖ ^ 2 := by
        rw [sum_product]
        simp only [mul_sum]
        refine sum_congr rfl fun p _ => sum_congr rfl fun a _ => sum_congr rfl fun c _ => ?_
        ring
    _ = ∑ p ∈ Ps, P p * cK α k ^ 2 * ∑ b ∈ As s, ∑ a ∈ upk s k b,
          wt ρ a * ‖mdiff (f p) b a‖ ^ 2 * ‖u b‖ ^ 2 := by
        refine sum_congr rfl fun p _ => ?_; rw [sum_swap_k]
    _ = ∑ b ∈ As s, ‖u b‖ ^ 2 * (cK α k ^ 2 * ∑ p ∈ Ps, P p *
          ∑ a ∈ upk s k b, wt ρ a * ‖mdiff (f p) b a‖ ^ 2) := by
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun b _ => sum_congr rfl fun p _ => sum_congr rfl fun a _ => ?_
        ring
    _ ≤ ∑ c ∈ As s, ‖u c‖ ^ 2 * (bk k ^ 2 * wt ρ c) :=
        sum_le_sum fun c hc => mul_le_mul_of_nonneg_left (H.at hρ (mem_As.mp hc) hk1)
          (sq_nonneg _)
    _ = bk k ^ 2 * nrm2 ρ s u := by
        rw [nrm2, mul_sum]; exact sum_congr rfl fun c _ => by ring

end CriticalCounting.Walks.Prop31.Lift
