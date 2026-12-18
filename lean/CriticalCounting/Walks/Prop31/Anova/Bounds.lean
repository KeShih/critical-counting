import CriticalCounting.Walks.Prop31.Anova.Swaps
import Mathlib.Analysis.Complex.Basic

/-!
# Supplementary bounds requested by the §4 blueprint (lane B1, lemmas A1(e),(h), A2, A3, A4)

Blueprint `B1-sec4.md`, §4 "Abstract finite-product lemmas used (for lane L2)":
* A1(e) `‖∑_{A ∈ 𝒮} φ_A‖² = ∑_{A ∈ 𝒮} ‖φ_A‖²` — `nsq_sum_anova`.
* A1(h) `‖Π_{>K}(φ + χ)‖ ≤ ‖Π_{>K}φ‖ + ‖χ‖` and `‖Π_{>K} φ‖ ≤ ‖φ‖` — `sqrt_tail_add_le`,
  `sqrt_tail_le` (via Minkowski `sqrt_nsq_add_le`).
* A2 `|φ_A(u)| ≤ 2^{|A|} sup |φ|` everywhere — `norm_avg_le`, `norm_anova_le`.
* A3 with the blueprint's sign `(-1)^{|Q∖I|}` — `swapDiff_eq_sdiff`.
* A4 swap invariance: exchanging `ω_j ↔ ω'_j` on any set of coordinates preserves `P ⊗ P` —
  `E2_sel_swap`.

No deviations.
-/

namespace CriticalCounting.Walks.Prop31.Anova

open Finset Function

set_option linter.unusedSectionVars false

universe u v

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {Ω : ι → Type v} [∀ i, Fintype (Ω i)]

/-- The blueprint's sign convention `(-1)^{|Q ∖ I|}` for `Δ_Q`. -/
lemma swapDiff_eq_sdiff (Q : Finset ι) (f : (∀ i, Ω i) → ℂ) (ω ω' : ∀ i, Ω i) :
    swapDiff Q f ω ω' =
      ∑ I ∈ Q.powerset, (-1 : ℂ) ^ (Q \ I).card * f (I.piecewise ω' ω) := by
  unfold swapDiff
  refine sum_congr rfl fun I hI => ?_
  have hIQ := mem_powerset.1 hI
  rw [card_sdiff_of_subset hIQ]
  have := card_le_card hIQ
  rw [show Q.card + I.card = (Q.card - I.card) + 2 * I.card by omega, pow_add, pow_mul]
  simp

namespace PW

variable (P : PW Ω)

/-- A1(e): Parseval for a subfamily of components. -/
lemma nsq_sum_anova (𝒮 : Finset (Finset ι)) (f : (∀ i, Ω i) → ℂ) :
    P.nsq (fun ω => ∑ A ∈ 𝒮, P.anova A f ω) = ∑ A ∈ 𝒮, P.nsq (P.anova A f) := by
  apply Complex.ofReal_injective
  rw [ofReal_nsq, P.ip_sum_sum, Complex.ofReal_sum]
  refine sum_congr rfl fun A hA => ?_
  rw [sum_eq_single_of_mem A hA (fun B _ hBA => P.ip_anova_ne (Ne.symm hBA) f f), ofReal_nsq]

/-- Minkowski's inequality in `L²(P)`. -/
lemma sqrt_nsq_add_le (u v : (∀ i, Ω i) → ℂ) :
    Real.sqrt (P.nsq (fun ω => u ω + v ω)) ≤ Real.sqrt (P.nsq u) + Real.sqrt (P.nsq v) := by
  have hu : P.nsq u = ∑ ω, P.wt ω * ‖u ω‖ ^ 2 := by
    simp [nsq, E, Complex.normSq_eq_norm_sq]
  have hv : P.nsq v = ∑ ω, P.wt ω * ‖v ω‖ ^ 2 := by
    simp [nsq, E, Complex.normSq_eq_norm_sq]
  have h1 : P.nsq (fun ω => u ω + v ω) ≤
      P.nsq u + P.nsq v + 2 * ∑ ω, P.wt ω * (‖u ω‖ * ‖v ω‖) := by
    rw [hu, hv, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    simp only [nsq, E, smul_eq_mul, Complex.normSq_eq_norm_sq]
    refine sum_le_sum fun ω _ => ?_
    have := norm_add_le (u ω) (v ω)
    have h2 : ‖u ω + v ω‖ ^ 2 ≤ (‖u ω‖ + ‖v ω‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) this 2
    have h3 := P.wt_nonneg ω
    nlinarith [mul_le_mul_of_nonneg_left h2 h3]
  have hcs : (∑ ω, P.wt ω * (‖u ω‖ * ‖v ω‖)) ^ 2 ≤ P.nsq u * P.nsq v := by
    rw [hu, hv]
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul _
      (fun ω _ => mul_nonneg (P.wt_nonneg ω) (sq_nonneg _))
      (fun ω _ => mul_nonneg (P.wt_nonneg ω) (sq_nonneg _)) (fun ω _ => le_of_eq (by ring))
  have hnu := P.nsq_nonneg u
  have hnv := P.nsq_nonneg v
  have hcross : ∑ ω, P.wt ω * (‖u ω‖ * ‖v ω‖) ≤ Real.sqrt (P.nsq u) * Real.sqrt (P.nsq v) := by
    rw [← Real.sqrt_mul hnu]
    exact Real.le_sqrt_of_sq_le hcs
  rw [Real.sqrt_le_left (by positivity)]
  have e1 := Real.sq_sqrt hnu
  have e2 := Real.sq_sqrt hnv
  nlinarith

/-- A1(h): `‖Π_{>K} φ‖ ≤ ‖φ‖`. -/
lemma sqrt_tail_le (K : ℕ) (φ : (∀ i, Ω i) → ℂ) :
    Real.sqrt (P.tail K φ) ≤ Real.sqrt (P.nsq φ) :=
  Real.sqrt_le_sqrt (P.tail_le_nsq K φ)

/-- A1(h): `‖Π_{>K}(φ + χ)‖ ≤ ‖Π_{>K} φ‖ + ‖χ‖`. -/
lemma sqrt_tail_add_le (K : ℕ) (φ χ : (∀ i, Ω i) → ℂ) :
    Real.sqrt (P.tail K (fun ω => φ ω + χ ω)) ≤ Real.sqrt (P.tail K φ) + Real.sqrt (P.nsq χ) := by
  rw [← P.nsq_high, P.high_add, ← P.nsq_high]
  refine (P.sqrt_nsq_add_le _ _).trans ?_
  have : Real.sqrt (P.nsq (P.high K χ)) ≤ Real.sqrt (P.nsq χ) := by
    rw [P.nsq_high]; exact P.sqrt_tail_le K χ
  linarith

/-- Conditional expectations are averages: `|E_B φ| ≤ sup |φ|` everywhere. -/
lemma norm_avg_le {f : (∀ i, Ω i) → ℂ} {M : ℝ} (hM : ∀ ω, ‖f ω‖ ≤ M) (T : Finset ι)
    (ω : ∀ i, Ω i) : ‖P.avg T f ω‖ ≤ M := by
  unfold avg
  calc ‖∑ η, P.wt η • f (T.piecewise η ω)‖ ≤ ∑ η, ‖P.wt η • f (T.piecewise η ω)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ η, P.wt η * M := by
        refine sum_le_sum fun η _ => ?_
        rw [norm_smul, Real.norm_of_nonneg (P.wt_nonneg η)]
        exact mul_le_mul_of_nonneg_left (hM _) (P.wt_nonneg η)
    _ = M := by rw [← sum_mul, P.sum_wt, one_mul]

/-- A2: `|φ_A(u)| ≤ 2^{|A|} sup |φ|` for every `u`. -/
lemma norm_anova_le {f : (∀ i, Ω i) → ℂ} {M : ℝ} (hM : ∀ ω, ‖f ω‖ ≤ M) (A : Finset ι)
    (ω : ∀ i, Ω i) : ‖P.anova A f ω‖ ≤ 2 ^ A.card * M := by
  unfold anova
  calc ‖∑ B ∈ A.powerset, (-1 : ℂ) ^ (A.card + B.card) * P.avg (univ \ B) f ω‖
      ≤ ∑ B ∈ A.powerset, ‖(-1 : ℂ) ^ (A.card + B.card) * P.avg (univ \ B) f ω‖ :=
        norm_sum_le _ _
    _ ≤ ∑ B ∈ A.powerset, M := by
        refine sum_le_sum fun B _ => ?_
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        exact P.norm_avg_le hM _ ω
    _ = 2 ^ A.card * M := by rw [sum_const, card_powerset, nsmul_eq_mul]; push_cast; ring

/-- Exchanging the coordinates selected by `c` between the two draws preserves the weights. -/
lemma wt_sel_mul (c : ι → Bool) (ω ω' : ∀ i, Ω i) :
    P.wt (sel c ω ω') * P.wt (sel c ω' ω) = P.wt ω * P.wt ω' := by
  unfold wt
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  cases h : c j <;> simp [sel, h, mul_comm]

/-- A4 (swap invariance): `(ω, ω') ↦ (sel c ω ω', sel c ω' ω)` (exchange `ω_j ↔ ω'_j` where
`c j`) preserves `P ⊗ P`. -/
theorem E2_sel_swap {M : Type*} [AddCommGroup M] [Module ℝ M] (c : ι → Bool)
    (F : (∀ i, Ω i) → (∀ i, Ω i) → M) :
    P.E2 (fun ω ω' => F (sel c ω ω') (sel c ω' ω)) = P.E2 F := by
  have hE2 : ∀ G : (∀ i, Ω i) → (∀ i, Ω i) → M,
      P.E2 G = ∑ x : (∀ i, Ω i) × (∀ i, Ω i), (P.wt x.1 * P.wt x.2) • G x.1 x.2 := by
    intro G
    simp only [E2, E, smul_sum, smul_smul, Fintype.sum_prod_type]
  let e : ((∀ i, Ω i) × (∀ i, Ω i)) → ((∀ i, Ω i) × (∀ i, Ω i)) :=
    fun x => (sel c x.1 x.2, sel c x.2 x.1)
  have he : Involutive e := by
    rintro ⟨ω, ω'⟩
    simp only [e, Prod.mk.injEq]
    constructor <;> funext j <;> cases h : c j <;> simp [sel, h]
  rw [hE2, hE2]
  have := Equiv.sum_comp (he.toPerm e)
    (fun x : (∀ i, Ω i) × (∀ i, Ω i) => (P.wt x.1 * P.wt x.2) • F x.1 x.2)
  simp only [Involutive.coe_toPerm, e] at this
  rw [← this]
  refine sum_congr rfl fun x _ => ?_
  rw [P.wt_sel_mul]

end PW

end CriticalCounting.Walks.Prop31.Anova
