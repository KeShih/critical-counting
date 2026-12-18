import CriticalCounting.Walks.Prop31.Anova.Decomp
import Mathlib.Analysis.Complex.Norm

/-!
# Order of a function, squared tails, and the product rule

Paper (§4, end of "Restoring legality"): *"Extend each retained component by zero on undefined
values of its own coordinates. Their sum has sup norm at most `(C(m+2))^{k+1}` ... Multiply by
the conjunction of all individual passes and chronological legality. ... Approximating the
indicator on the original product to order `r = O(L+(k+1)log(m+2))` therefore suffices, with the
constant chosen to pay the sup norm. The resulting order `k+r` gives the required single-scale
bound."*

Definitions.
* `P.LowOrder k g`: every component `g_A` with `|A| > k` vanishes.
* `P.high r f = ∑_{|A|>r} f_A` and `P.tail r f = ∑_{|A|>r} ‖f_A‖²` (the squared tail above
  order `r`); `nsq_high : ‖high r f‖² = tail r f`.

Main results.
* Degrees add: `LowOrder.mul` (`(f_A ψ_B)` depends only on `A ∪ B`), `LowOrder.avg`.
* `tail_le_of_lowOrder`: `tail r f ≤ ‖f - g‖²` for every `g` of order `≤ r`.
* Product rule, exact form `tail_mul_le_of_lowOrder`: if `g` has order `≤ k` and `|g| ≤ M` on the
  support of the product law (`P.wt ω ≠ 0`), then `tail_{k+r}(g ψ) ≤ M² tail_r(ψ)` (no assumption
  on `ψ`); `tail_mul_le_of_sum_depOn` is the same with `g = ∑_B φ^{(B)}`, `φ^{(B)}` depending only
  on `B`, `|B| ≤ k` (blueprint A7).
* `high_eq_zero_of_sum_depOn`: `Π_{>K}` kills finite sums of functions of `≤ K` coordinates.
* Product rule, general form `tail_mul_le`: if `|ψ| ≤ 1`, `g` has order `≤ k`, `|g| ≤ M` (both on
  the support), then
  `tail_{k+r}(f ψ) ≤ 2‖f - g‖² + 2M² tail_r(ψ)`; with `g` the low part of `f`
  (`tail_mul_le_low`): `tail_{k+r}(f ψ) ≤ 2 tail_k(f) + 2M² tail_r(ψ)`.

Deviation (brief): the brief suggested "sup norm of `f` ≤ `M`"; the correct hypothesis is a sup
bound on the low-order part `g` that is kept (exactly as in the paper, where the sup bound is
proved for the sum of retained components).  With only `|f| ≤ M` the cross term `f_{>k} ψ_{≤r}`
is not controlled.
-/

namespace CriticalCounting.Walks.Prop31.Anova

open Finset Function

set_option linter.unusedSectionVars false

universe u v

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {Ω : ι → Type v} [∀ i, Fintype (Ω i)]

namespace PW

variable (P : PW Ω)

/-- `g` has ANOVA order at most `k`. -/
def LowOrder (k : ℕ) (g : (∀ i, Ω i) → ℂ) : Prop :=
  ∀ A : Finset ι, k < A.card → P.anova A g = fun _ => 0

/-- The part of `f` of order above `r`. -/
noncomputable def high (r : ℕ) (f : (∀ i, Ω i) → ℂ) (ω : ∀ i, Ω i) : ℂ :=
  ∑ A ∈ univ.filter (fun A : Finset ι => r < A.card), P.anova A f ω

/-- The squared tail of `f` above order `r`: `∑_{|A|>r} ‖f_A‖²`. -/
noncomputable def tail (r : ℕ) (f : (∀ i, Ω i) → ℂ) : ℝ :=
  ∑ A ∈ univ.filter (fun A : Finset ι => r < A.card), P.nsq (P.anova A f)

variable {P}

lemma lowOrder_of_depOn {S : Finset ι} {k : ℕ} {g : (∀ i, Ω i) → ℂ} (hg : DepOn S g)
    (hk : S.card ≤ k) : P.LowOrder k g := fun A hA =>
  P.anova_of_depOn hg fun h => absurd (card_le_card h) (by omega)

lemma LowOrder.mono {k k' : ℕ} {g : (∀ i, Ω i) → ℂ} (h : P.LowOrder k g) (hk : k ≤ k') :
    P.LowOrder k' g := fun A hA => h A (by omega)

lemma LowOrder.add {k : ℕ} {g h : (∀ i, Ω i) → ℂ} (hg : P.LowOrder k g) (hh : P.LowOrder k h) :
    P.LowOrder k (fun ω => g ω + h ω) := fun A hA => by
  rw [P.anova_add, hg A hA, hh A hA]; simp

lemma LowOrder.sub {k : ℕ} {g h : (∀ i, Ω i) → ℂ} (hg : P.LowOrder k g) (hh : P.LowOrder k h) :
    P.LowOrder k (fun ω => g ω - h ω) := fun A hA => by
  rw [P.anova_sub, hg A hA, hh A hA]; simp

lemma lowOrder_sum {κ : Type*} {k : ℕ} (s : Finset κ) {F : κ → (∀ i, Ω i) → ℂ}
    (hF : ∀ a ∈ s, P.LowOrder k (F a)) : P.LowOrder k (fun ω => ∑ a ∈ s, F a ω) :=
  fun A hA => by
    rw [P.anova_sum]
    funext ω
    exact sum_eq_zero fun a ha => by rw [hF a ha A hA]

lemma LowOrder.const_mul {k : ℕ} {g : (∀ i, Ω i) → ℂ} (hg : P.LowOrder k g) (c : ℂ) :
    P.LowOrder k (fun ω => c * g ω) := fun A hA => by
  rw [P.anova_const_mul, hg A hA]; simp

lemma lowOrder_zero (k : ℕ) : P.LowOrder k (fun _ => 0) := fun A _ => P.anova_zero A

lemma lowOrder_anova (A : Finset ι) (f : (∀ i, Ω i) → ℂ) : P.LowOrder A.card (P.anova A f) :=
  lowOrder_of_depOn (P.depOn_anova A f) le_rfl

/-- A function of order `≤ k` is the sum of its components of order `≤ k`. -/
lemma LowOrder.eq_sum {k : ℕ} {g : (∀ i, Ω i) → ℂ} (hg : P.LowOrder k g) (ω : ∀ i, Ω i) :
    g ω = ∑ A ∈ univ.filter (fun A : Finset ι => A.card ≤ k), P.anova A g ω := by
  rw [← P.sum_anova g ω, ← sum_filter_add_sum_filter_not univ (fun A : Finset ι => A.card ≤ k)]
  rw [sum_eq_zero (s := univ.filter (fun A : Finset ι => ¬ A.card ≤ k)) (fun A hA => by
    rw [hg A (by simp at hA; omega)]), add_zero]

/-- Degrees add under products. -/
lemma LowOrder.mul {k k' : ℕ} {g h : (∀ i, Ω i) → ℂ} (hg : P.LowOrder k g)
    (hh : P.LowOrder k' h) : P.LowOrder (k + k') (fun ω => g ω * h ω) := by
  have heq : (fun ω => g ω * h ω) = fun ω =>
      ∑ A ∈ univ.filter (fun A : Finset ι => A.card ≤ k),
        ∑ B ∈ univ.filter (fun B : Finset ι => B.card ≤ k'), P.anova A g ω * P.anova B h ω := by
    funext ω
    rw [hg.eq_sum ω, hh.eq_sum ω, sum_mul_sum]
  rw [heq]
  refine lowOrder_sum _ fun A hA => lowOrder_sum _ fun B hB => ?_
  simp only [mem_filter, mem_univ, true_and] at hA hB
  refine lowOrder_of_depOn ((P.depOn_anova A g).comp₂ (P.depOn_anova B h) (· * ·)) ?_
  exact (card_union_le A B).trans (by omega)

/-- Conditional expectations do not raise the order. -/
lemma LowOrder.avg {k : ℕ} {g : (∀ i, Ω i) → ℂ} (hg : P.LowOrder k g) (T : Finset ι) :
    P.LowOrder k (P.avg T g) := by
  have heq : P.avg T g = fun ω => ∑ A ∈ univ.filter (fun A : Finset ι => A.card ≤ k),
      P.avg T (P.anova A g) ω := by
    rw [← P.avg_sum]
    congr 1
    funext ω
    exact hg.eq_sum ω
  rw [heq]
  refine lowOrder_sum _ fun A hA => ?_
  simp only [mem_filter, mem_univ, true_and] at hA
  exact lowOrder_of_depOn (PW.DepOn.avg P (P.depOn_anova A g) T) hA

/-! ### High parts and tails -/

lemma anova_high (r : ℕ) (f : (∀ i, Ω i) → ℂ) (B : Finset ι) :
    P.anova B (P.high r f) = if r < B.card then P.anova B f else fun _ => 0 := by
  unfold high
  rw [P.anova_sum]
  simp only [P.anova_anova]
  funext ω
  split_ifs with hB
  · rw [sum_eq_single_of_mem B (by simp [hB]) (fun A _ hAB => by simp [Ne.symm hAB])]
    simp
  · exact sum_eq_zero fun A hA => by
      have : B ≠ A := fun h => hB (by subst h; simpa using hA)
      simp [this]

lemma nsq_high (r : ℕ) (f : (∀ i, Ω i) → ℂ) : P.nsq (P.high r f) = P.tail r f := by
  rw [P.nsq_eq_sum_anova, tail, ← sum_filter_add_sum_filter_not univ
    (fun A : Finset ι => r < A.card)]
  rw [sum_eq_zero (s := univ.filter (fun A : Finset ι => ¬ r < A.card)) (fun A hA => by
    simp only [mem_filter, mem_univ, true_and] at hA
    rw [anova_high, if_neg hA]; simp [nsq, E]), add_zero]
  refine sum_congr rfl fun A hA => ?_
  simp only [mem_filter, mem_univ, true_and] at hA
  rw [anova_high, if_pos hA]

lemma tail_nonneg (r : ℕ) (f : (∀ i, Ω i) → ℂ) : 0 ≤ P.tail r f :=
  sum_nonneg fun _ _ => P.nsq_nonneg _

lemma tail_le_nsq (r : ℕ) (f : (∀ i, Ω i) → ℂ) : P.tail r f ≤ P.nsq f := by
  rw [P.nsq_eq_sum_anova f]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun A _ _ => P.nsq_nonneg _

lemma tail_mono {r r' : ℕ} (h : r ≤ r') (f : (∀ i, Ω i) → ℂ) : P.tail r' f ≤ P.tail r f :=
  sum_le_sum_of_subset_of_nonneg (fun A hA => by simp at hA ⊢; omega)
    fun A _ _ => P.nsq_nonneg _

lemma high_add (r : ℕ) (f g : (∀ i, Ω i) → ℂ) :
    P.high r (fun ω => f ω + g ω) = fun ω => P.high r f ω + P.high r g ω := by
  funext ω
  simp only [high, P.anova_add, sum_add_distrib]

lemma high_sub (r : ℕ) (f g : (∀ i, Ω i) → ℂ) :
    P.high r (fun ω => f ω - g ω) = fun ω => P.high r f ω - P.high r g ω := by
  funext ω
  simp only [high, P.anova_sub, sum_sub_distrib]

lemma LowOrder.high_eq_zero {r : ℕ} {g : (∀ i, Ω i) → ℂ} (hg : P.LowOrder r g) :
    P.high r g = fun _ => 0 := by
  funext ω
  exact sum_eq_zero fun A hA => by
    simp only [mem_filter, mem_univ, true_and] at hA
    rw [hg A hA]

/-- The low part `f - high r f` has order at most `r`. -/
lemma lowOrder_sub_high (r : ℕ) (f : (∀ i, Ω i) → ℂ) :
    P.LowOrder r (fun ω => f ω - P.high r f ω) := fun A hA => by
  rw [P.anova_sub, anova_high, if_pos hA]; simp

lemma tail_eq_of_lowOrder {r : ℕ} {f g : (∀ i, Ω i) → ℂ} (hg : P.LowOrder r g) :
    P.tail r (fun ω => f ω - g ω) = P.tail r f := by
  rw [← nsq_high, ← nsq_high, high_sub, hg.high_eq_zero]
  simp

/-- The squared tail above `r` is at most the squared distance to any function of order `≤ r`. -/
lemma tail_le_of_lowOrder {r : ℕ} {f g : (∀ i, Ω i) → ℂ} (hg : P.LowOrder r g) :
    P.tail r f ≤ P.nsq (fun ω => f ω - g ω) := by
  rw [← tail_eq_of_lowOrder hg]
  exact tail_le_nsq r _

lemma tail_add_le (r : ℕ) (f g : (∀ i, Ω i) → ℂ) :
    P.tail r (fun ω => f ω + g ω) ≤ 2 * P.tail r f + 2 * P.tail r g := by
  rw [← nsq_high, ← nsq_high, ← nsq_high, high_add]
  exact P.nsq_add_le _ _

/-- `‖g h‖² ≤ M² ‖h‖²` if `|g| ≤ M` on the support of the product law. -/
lemma nsq_mul_le {g h : (∀ i, Ω i) → ℂ} {M : ℝ} (hM : ∀ ω, P.wt ω ≠ 0 → ‖g ω‖ ≤ M) :
    P.nsq (fun ω => g ω * h ω) ≤ M ^ 2 * P.nsq h := by
  simp only [nsq, E, smul_eq_mul, mul_sum]
  refine sum_le_sum fun ω _ => ?_
  rw [Complex.normSq_mul]
  by_cases hw : P.wt ω = 0
  · rw [hw]; simp
  have h1 : Complex.normSq (g ω) ≤ M ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hM ω hw) 2
  have h2 := Complex.normSq_nonneg (h ω)
  have h3 := P.wt_nonneg ω
  nlinarith [mul_le_mul_of_nonneg_right h1 h2]

/-- Product rule, exact form: `g` of order `≤ k` with `|g| ≤ M`. -/
theorem tail_mul_le_of_lowOrder {k r : ℕ} {g ψ : (∀ i, Ω i) → ℂ} {M : ℝ}
    (hg : P.LowOrder k g) (hM : ∀ ω, P.wt ω ≠ 0 → ‖g ω‖ ≤ M) :
    P.tail (k + r) (fun ω => g ω * ψ ω) ≤ M ^ 2 * P.tail r ψ := by
  have hlow : P.LowOrder (k + r) (fun ω => g ω * (ψ ω - P.high r ψ ω)) :=
    hg.mul (lowOrder_sub_high r ψ)
  refine (tail_le_of_lowOrder hlow).trans ?_
  have : (fun ω => g ω * ψ ω - g ω * (ψ ω - P.high r ψ ω)) = fun ω => g ω * P.high r ψ ω := by
    funext ω; ring
  rw [this, ← nsq_high]
  exact nsq_mul_le hM

/-- Product rule, general form. -/
theorem tail_mul_le {k r : ℕ} {f g ψ : (∀ i, Ω i) → ℂ} {M : ℝ} (hg : P.LowOrder k g)
    (hM : ∀ ω, P.wt ω ≠ 0 → ‖g ω‖ ≤ M) (hψ : ∀ ω, P.wt ω ≠ 0 → ‖ψ ω‖ ≤ 1) :
    P.tail (k + r) (fun ω => f ω * ψ ω) ≤
      2 * P.nsq (fun ω => f ω - g ω) + 2 * (M ^ 2 * P.tail r ψ) := by
  have hsplit : (fun ω => f ω * ψ ω) =
      fun ω => (fun ω => (f ω - g ω) * ψ ω) ω + (fun ω => g ω * ψ ω) ω := by
    funext ω; ring
  rw [hsplit]
  refine (tail_add_le _ _ _).trans ?_
  have h1 : P.tail (k + r) (fun ω => (f ω - g ω) * ψ ω) ≤ P.nsq (fun ω => f ω - g ω) := by
    refine (tail_le_nsq _ _).trans ?_
    have := nsq_mul_le (P := P) (h := fun ω => f ω - g ω) (g := ψ) (M := 1) hψ
    simp only [one_pow, one_mul] at this
    refine le_of_eq_of_le ?_ this
    exact P.nsq_congr fun ω => mul_comm _ _
  have h2 := tail_mul_le_of_lowOrder (r := r) (ψ := ψ) hg hM
  linarith

/-- Product rule with the low part of `f`: if `|ψ| ≤ 1` and the part of `f` of order `≤ k` is
bounded by `M`, then `tail_{k+r}(f ψ) ≤ 2 tail_k(f) + 2 M² tail_r(ψ)`. -/
theorem tail_mul_le_low {k r : ℕ} {f ψ : (∀ i, Ω i) → ℂ} {M : ℝ}
    (hM : ∀ ω, P.wt ω ≠ 0 → ‖f ω - P.high k f ω‖ ≤ M)
    (hψ : ∀ ω, P.wt ω ≠ 0 → ‖ψ ω‖ ≤ 1) :
    P.tail (k + r) (fun ω => f ω * ψ ω) ≤ 2 * P.tail k f + 2 * (M ^ 2 * P.tail r ψ) := by
  have := tail_mul_le (f := f) (r := r) (lowOrder_sub_high k f) hM hψ
  have h : P.nsq (fun ω => f ω - (f ω - P.high k f ω)) = P.tail k f := by
    rw [← nsq_high]; exact P.nsq_congr fun ω => by ring
  rwa [h] at this

/-- `Π_{>K} φ = 0` if `φ` is a finite sum of functions each depending on at most `K`
coordinates. -/
lemma high_eq_zero_of_sum_depOn {κ : Type*} {K : ℕ} (s : Finset κ) (B : κ → Finset ι)
    (φ : κ → (∀ i, Ω i) → ℂ) (hdep : ∀ b ∈ s, DepOn (B b) (φ b)) (hcard : ∀ b ∈ s, (B b).card ≤ K) :
    P.high K (fun ω => ∑ b ∈ s, φ b ω) = fun _ => 0 :=
  LowOrder.high_eq_zero (lowOrder_sum s fun b hb => lowOrder_of_depOn (hdep b hb) (hcard b hb))

/-- Product rule in the blueprint's form (A7): `φ = ∑_{B ∈ 𝒮} φ^{(B)}` with `φ^{(B)}` depending
only on `B`, `|B| ≤ k`, and `|φ| ≤ M` on the support; then `τ_{>k+r}(φ ψ) ≤ M² τ_{>r}(ψ)`. -/
theorem tail_mul_le_of_sum_depOn {κ : Type*} {k r : ℕ} (s : Finset κ) (B : κ → Finset ι)
    (φ : κ → (∀ i, Ω i) → ℂ) (hdep : ∀ b ∈ s, DepOn (B b) (φ b))
    (hcard : ∀ b ∈ s, (B b).card ≤ k) {ψ : (∀ i, Ω i) → ℂ} {M : ℝ}
    (hM : ∀ ω, P.wt ω ≠ 0 → ‖∑ b ∈ s, φ b ω‖ ≤ M) :
    P.tail (k + r) (fun ω => (∑ b ∈ s, φ b ω) * ψ ω) ≤ M ^ 2 * P.tail r ψ :=
  tail_mul_le_of_lowOrder (g := fun ω => ∑ b ∈ s, φ b ω)
    (lowOrder_sum s fun b hb => lowOrder_of_depOn (hdep b hb) (hcard b hb)) hM

end PW

end CriticalCounting.Walks.Prop31.Anova
