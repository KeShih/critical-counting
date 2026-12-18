import CriticalCounting.Walks.Prop31.Lift.Perturb
import Mathlib.Algebra.BigOperators.Field

/-!
# Walks Prop 3.1, lane L6: (eq:diag) ⇒ the perturbation bound, minus sign (blueprint B2 S6.6)

Paper (*Critical Ising and hard-core counting by compressing walks*, §6, tex 486–490): see
`Perturb.lean`. Blueprint B2 S6.6, "Proof, minus sign": by S6.3(ii)
`f̃⁻ − M_f = Σ_k N_k⁻`, `(N_k⁻ v)(b) = Σ_{a ≽ b, |a| = |b|+k ≤ s} (π(a)/π(b)) (c_{|a|}/c_{|b|})
∂_{a∖b} f(b) v(a)`; Cauchy–Schwarz in the weighted sum over `a`, then (H) summed over `p`
first, then `(c_{t+k}/(c_t c_k))² = C(t+k,k)⁻¹` and the count `#{b ≼ a : |b| + k = |a|} = C(|a|,k)`.

Main statement: `diag_perturb_minus`; and `diag_perturb` for both signs (`Sgn`, `lift`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Lift

open Asg

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
  [∀ j, DecidableEq (Ω j)] [∀ j, Fintype (Ω j)]

/-- The `k`-th upper block row of `f̃⁻ − M_f`. -/
def NkM (ρ : ∀ j, Ω j → ℝ) (α : ℝ) (s k : ℕ) (f v : Asg Ω → ℂ) (b : Asg Ω) : ℂ :=
  ∑ a ∈ upk s k b, ((wt ρ a / wt ρ b * (cK α (sz a) / cK α (sz b)) : ℝ) : ℂ) * mdiff f b a * v a

lemma liftM_decomp {ρ : ∀ j, Ω j → ℝ} (hρ : ∀ j ω, 0 < ρ j ω) {α : ℝ} (hα : 0 < α)
    (f v : Asg Ω → ℂ) {s : ℕ} {b : Asg Ω} (hb : sz b ≤ s) :
    liftM ρ α s f v b - mulF f v b = ∑ k ∈ Icc 1 s, NkM ρ α s k f v b := by
  have hmem : b ∈ (sups b).filter (fun a => sz a ≤ s) := by
    simp only [mem_filter, mem_sups]; exact ⟨sub_refl b, hb⟩
  rw [liftM, ← add_sum_erase _ _ hmem, mdiff_self, mulF, div_self (wt_pos hρ b).ne',
    div_self (cK_pos hα _).ne']
  simp only [mul_one, Complex.ofReal_one, one_mul, add_sub_cancel_left]
  rw [← sum_fiberwise_of_maps_to (g := fun a => sz a - sz b) (t := Icc 1 s)]
  · refine sum_congr rfl fun k hk => ?_
    rw [NkM]
    refine sum_congr ?_ fun _ _ => rfl
    ext a
    simp only [mem_filter, mem_erase, mem_sups, mem_Icc, upk] at hk ⊢
    constructor
    · rintro ⟨⟨_, hb', ha⟩, hk'⟩
      have := sz_le_of_sub hb'
      exact ⟨hb', by omega, ha⟩
    · rintro ⟨hb', hk', ha⟩
      refine ⟨⟨fun e => ?_, hb', ha⟩, by omega⟩
      subst e; omega
  · intro a ha
    simp only [mem_erase, mem_filter, mem_sups] at ha
    have := sz_lt_of_sub_ne ha.2.1 (Ne.symm ha.1)
    simp only [mem_Icc]; omega

/-- `(c_t / (c_{t−k} c_k))² = C(t,k)⁻¹`. -/
lemma cK_ratio_sq {α : ℝ} (hα : 0 < α) {t k : ℕ} (hk : k ≤ t) :
    (cK α t / (cK α (t - k) * cK α k)) ^ 2 = 1 / (t.choose k : ℝ) := by
  have key := choose_cK_sq hα hk
  have h1 : cK α (t - k) ≠ 0 := (cK_pos hα _).ne'
  have h2 : cK α k ≠ 0 := (cK_pos hα _).ne'
  have h3 : (t.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
  rw [div_pow, mul_pow]
  field_simp
  linarith [key]

/-- **B2 S6.6, minus sign**: (eq:diag) ⇒ `Σ_p P(p) ‖(f̃_p⁻ − M_{f_p}) v‖² ≤ (Σ_{k=1}^s b_k)² ‖v‖²`
on `ℋ_s`. -/
theorem diag_perturb_minus {ρ : ∀ j, Ω j → ℝ} (hρ : ∀ j ω, 0 < ρ j ω) {α : ℝ} (hα : 0 < α)
    {s : ℕ} {Pt : Type*} (Ps : Finset Pt) (P : Pt → ℝ) (hP : ∀ p ∈ Ps, 0 ≤ P p)
    (f : Pt → Asg Ω → ℂ) (bk : ℕ → ℝ) (hb : ∀ k, 0 ≤ bk k) (H : DiagH ρ α s Ps P f bk)
    (v : Asg Ω → ℂ) :
    ∑ p ∈ Ps, P p * nrm2 ρ s (fun b => liftM ρ α s (f p) v b - mulF (f p) v b)
      ≤ (∑ k ∈ Icc 1 s, bk k) ^ 2 * nrm2 ρ s v := by
  have e1 : ∑ p ∈ Ps, P p * nrm2 ρ s (fun b => liftM ρ α s (f p) v b - mulF (f p) v b)
      = ∑ i ∈ Ps ×ˢ As s, (P i.1 * wt ρ i.2) * ‖∑ k ∈ Icc 1 s, NkM ρ α s k (f i.1) v i.2‖ ^ 2 := by
    rw [sum_product]
    refine sum_congr rfl fun p _ => ?_
    rw [nrm2, mul_sum]
    refine sum_congr rfl fun b hb => ?_
    rw [liftM_decomp hρ hα _ _ (mem_As.mp hb)]; ring
  rw [e1]
  refine minkowski_sq _ _ (fun i hi => ?_) _ _ bk (fun k _ => hb k) _ (nrm2_nonneg hρ s v)
    fun k hk => ?_
  · simp only [mem_product] at hi; exact mul_nonneg (hP _ hi.1) (wt_pos hρ _).le
  have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
  -- the `p`-independent factor
  set Y : Asg Ω → ℝ := fun b =>
    ∑ a ∈ upk s k b, wt ρ a / wt ρ b / ((sz a).choose k : ℝ) * ‖v a‖ ^ 2 with hY
  clear_value Y
  have hpt : ∀ b ∈ As s, ∑ p ∈ Ps, P p * ‖NkM ρ α s k (f p) v b‖ ^ 2 ≤ bk k ^ 2 * Y b := by
    intro b hbs
    have hwb := wt_pos hρ b
    have hw : ∀ a ∈ upk s k b, 0 ≤ wt ρ a / wt ρ b := fun a _ => (div_pos (wt_pos hρ a) hwb).le
    have hCS : ∀ p, ‖NkM ρ α s k (f p) v b‖ ^ 2
        ≤ (cK α k ^ 2 * ∑ a ∈ upk s k b, wt ρ a * ‖mdiff (f p) b a‖ ^ 2) / wt ρ b * Y b := by
      intro p
      have h := norm_wsum_sq_le (upk s k b) (fun a => wt ρ a / wt ρ b) hw
        (fun a => (cK α k : ℂ) * mdiff (f p) b a)
        (fun a => ((cK α (sz a) / (cK α (sz b) * cK α k) : ℝ) : ℂ) * v a)
      have eN : NkM ρ α s k (f p) v b = ∑ a ∈ upk s k b, ((wt ρ a / wt ρ b : ℝ) : ℂ) *
          ((cK α k : ℂ) * mdiff (f p) b a) *
          (((cK α (sz a) / (cK α (sz b) * cK α k) : ℝ) : ℂ) * v a) := by
        refine sum_congr rfl fun a _ => ?_
        have h1 : (cK α k : ℂ) ≠ 0 := by exact_mod_cast (cK_pos hα k).ne'
        have h2 : (cK α (sz b) : ℂ) ≠ 0 := by exact_mod_cast (cK_pos hα _).ne'
        push_cast
        field_simp
      have eX : ∑ a ∈ upk s k b, wt ρ a / wt ρ b * ‖(cK α k : ℂ) * mdiff (f p) b a‖ ^ 2
          = (cK α k ^ 2 * ∑ a ∈ upk s k b, wt ρ a * ‖mdiff (f p) b a‖ ^ 2) / wt ρ b := by
        rw [mul_sum, sum_div]
        refine sum_congr rfl fun a _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]; ring
      have eY : ∑ a ∈ upk s k b, wt ρ a / wt ρ b *
          ‖((cK α (sz a) / (cK α (sz b) * cK α k) : ℝ) : ℂ) * v a‖ ^ 2 = Y b := by
        rw [hY]
        refine sum_congr rfl fun a ha => ?_
        simp only [upk, mem_filter] at ha
        have hsz : sz b = sz a - k := by omega
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, hsz,
          cK_ratio_sq hα (by omega)]
        ring
      rw [eN]
      calc _ ≤ _ := h
        _ = _ := by rw [eX, eY]
    have hY0 : 0 ≤ Y b := hY ▸ sum_nonneg fun a ha =>
      mul_nonneg (div_nonneg (hw a ha) (Nat.cast_nonneg _)) (sq_nonneg _)
    calc ∑ p ∈ Ps, P p * ‖NkM ρ α s k (f p) v b‖ ^ 2
        ≤ ∑ p ∈ Ps, P p * ((cK α k ^ 2 * ∑ a ∈ upk s k b, wt ρ a * ‖mdiff (f p) b a‖ ^ 2)
            / wt ρ b * Y b) := sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hCS p) (hP p hp)
      _ = (cK α k ^ 2 * ∑ p ∈ Ps, P p * ∑ a ∈ upk s k b, wt ρ a * ‖mdiff (f p) b a‖ ^ 2)
            / wt ρ b * Y b := by
          rw [mul_sum, sum_div, sum_mul]
          refine sum_congr rfl fun p _ => ?_; ring
      _ ≤ (bk k ^ 2 * wt ρ b) / wt ρ b * Y b :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (H.at hρ (mem_As.mp hbs) hk1)
            hwb.le) hY0
      _ = bk k ^ 2 * Y b := by field_simp
  calc ∑ i ∈ Ps ×ˢ As s, P i.1 * wt ρ i.2 * ‖NkM ρ α s k (f i.1) v i.2‖ ^ 2
      = ∑ b ∈ As s, wt ρ b * ∑ p ∈ Ps, P p * ‖NkM ρ α s k (f p) v b‖ ^ 2 := by
        rw [sum_product, sum_comm]
        refine sum_congr rfl fun b _ => ?_
        rw [mul_sum]; exact sum_congr rfl fun p _ => by ring
    _ ≤ ∑ b ∈ As s, wt ρ b * (bk k ^ 2 * Y b) :=
        sum_le_sum fun b hb' => mul_le_mul_of_nonneg_left (hpt b hb') (wt_pos hρ b).le
    _ = bk k ^ 2 * ∑ b ∈ As s, ∑ a ∈ upk s k b,
          wt ρ a / ((sz a).choose k : ℝ) * ‖v a‖ ^ 2 := by
        rw [mul_sum]; refine sum_congr rfl fun b _ => ?_
        rw [hY, mul_sum, mul_sum, mul_sum]; refine sum_congr rfl fun a _ => ?_
        have := (wt_pos hρ b).ne'
        field_simp
    _ = bk k ^ 2 * ∑ a ∈ As s, ∑ c ∈ (subs a).filter (fun c => sz c + k = sz a),
          wt ρ a / ((sz a).choose k : ℝ) * ‖v a‖ ^ 2 := by
        rw [sum_swap_k]
    _ ≤ bk k ^ 2 * nrm2 ρ s v := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => ?_) (sq_nonneg _)
        rw [sum_const, nsmul_eq_mul]
        by_cases hka : k ≤ sz a
        · rw [card_subs_sz a hka]
          have : ((sz a).choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hka).ne'
          rw [show ((sz a).choose k : ℝ) * (wt ρ a / ((sz a).choose k : ℝ) * ‖v a‖ ^ 2)
            = wt ρ a * ‖v a‖ ^ 2 by field_simp]
        · have : (subs a).filter (fun c => sz c + k = sz a) = ∅ := by
            ext c; simp only [mem_filter, notMem_empty, iff_false, not_and]; intro _; omega
          rw [this, card_empty, Nat.cast_zero, zero_mul]
          exact mul_nonneg (wt_pos hρ a).le (sq_nonneg _)

/-! ### Both signs -/

/-- The sign of a lift. -/
inductive Sgn
  | plus
  | minus
  deriving DecidableEq

/-- The lift of either sign acting on `ℋ_s`: `f̃⁺ = Φ M_f Φ⁻¹`, `f̃⁻ = Ψ M_f Ψ⁻¹`. -/
def lift (ρ : ∀ j, Ω j → ℝ) (α : ℝ) (s : ℕ) : Sgn → (Asg Ω → ℂ) → (Asg Ω → ℂ) → Asg Ω → ℂ
  | .plus => liftP α
  | .minus => liftM ρ α s

/-- **B2 S6.6** for both signs. -/
theorem diag_perturb {ρ : ∀ j, Ω j → ℝ} (hρ : ∀ j ω, 0 < ρ j ω) {α : ℝ} (hα : 0 < α)
    {s : ℕ} {Pt : Type*} (Ps : Finset Pt) (P : Pt → ℝ) (hP : ∀ p ∈ Ps, 0 ≤ P p)
    (f : Pt → Asg Ω → ℂ) (bk : ℕ → ℝ) (hb : ∀ k, 0 ≤ bk k) (H : DiagH ρ α s Ps P f bk)
    (σ : Sgn) (u : Asg Ω → ℂ) :
    ∑ p ∈ Ps, P p * nrm2 ρ s (fun a => lift ρ α s σ (f p) u a - mulF (f p) u a)
      ≤ (∑ k ∈ Icc 1 s, bk k) ^ 2 * nrm2 ρ s u := by
  cases σ with
  | plus => exact diag_perturb_plus hρ hα Ps P hP f bk hb H u
  | minus => exact diag_perturb_minus hρ hα Ps P hP f bk hb H u

end CriticalCounting.Walks.Prop31.Lift
