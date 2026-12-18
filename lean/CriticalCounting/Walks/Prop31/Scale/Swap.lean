import CriticalCounting.Walks.Prop31.Scale.Chord
import Mathlib.Algebra.Order.Chebyshev

/-!
# Walks/Prop31/Scale/Swap: the replacement estimate and the tail of the virtual readout (B1 S13, S14)

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §4 "Replacing
intervals" (`paper/critical-counting-walks.tex`):

> On the product of passing words compute a virtual readout on their union of erasures [...]
> A difference between two assignments is the difference of their increments to the common union.
> Tensoring gives `2^R` signed addition differences, each based at a full draw with independent
> opposite words on `Q`. Cauchy–Schwarz over orientations, Lemma 4.1 with this base and the bounded
> exceptional term give `2^R Σ_A binom(|A|,R) ‖f_A‖² = Σ_{|Q|=R} E|Δ_Q f|² ≤ 4^R P^R + (C(m+1))^R e^{-L⁴}`
> (eq:swaps). [...] Taking a sufficiently large polynomial `k` makes the squared tail above `k` at
> most `e^{-10L}` since `binom(k,R) ≥ (k/R)^R`.

Blueprint `B1-sec4.md` S13 (= L2's A5 `swapDiff_unionFun`), S14 (L2's A3 `tail_le_swaps`, A4
`E2_sel_swap`).

## Result (abstract; instantiated in `Main.lean`)

`swap_tail`: on any finite product law `ρ`, for `φ(ω) = F(E₀ ∪ ⋃_a D_a(ω_a))` with `|F| ≤ 1`, if a
set of "good" bases `ω` has complement of mass `≤ δ` and for every good base the addition
differences satisfy `Σ_{|Q|=R} E_{ω'} |Σ_{I ⊆ Q} (−1)^{|Q∖I|} F(base(ω) ∪ ⋃_{j∈I} D_j(ω'_j))|² ≤ B`
(the conclusion of Lemma 4.1), then for `1 ≤ R ≤ k`:
`τ_{>k}(φ) ≤ (R/k)^R (1/2)^R 4^R (B + binom(m,R) 4^R δ)`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.Prop31.Scale

open Finset Function CriticalCounting.Walks.Prop31.Anova

universe u v w

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {Ω : ι → Type v} [∀ i, Fintype (Ω i)]
  {V : Type w} [DecidableEq V]

/-- The addition differences based at the full draw of `ω₁`, adding the words of `ω₂` on `Q`. -/
def addD (D : ∀ a, Ω a → Finset V) (E₀ : Finset V) (F : Finset V → ℂ) (Q : Finset ι)
    (ω₁ ω₂ : ∀ i, Ω i) : ℂ :=
  ∑ I ∈ Q.powerset, (-1 : ℂ) ^ (Q \ I).card *
    F (E₀ ∪ univ.biUnion (fun a => D a (ω₁ a)) ∪ I.biUnion (fun j => D j (ω₂ j)))

lemma neg_one_pow_sdiff {Q I : Finset ι} (hI : I ⊆ Q) :
    (-1 : ℂ) ^ (Q.card + I.card) = (-1 : ℂ) ^ (Q \ I).card := by
  rw [card_sdiff_of_subset hI]
  have := card_le_card hI
  rw [show Q.card + I.card = (Q.card - I.card) + 2 * I.card by omega, pow_add, pow_mul]
  simp

/-- **S13**: replacement differences are signed sums of addition differences at swapped draws. -/
lemma swapDiff_eq_addD (D : ∀ a, Ω a → Finset V) (E₀ : Finset V) (F : Finset V → ℂ)
    (Q : Finset ι) (ω ω' : ∀ i, Ω i) :
    swapDiff Q (unionFun D E₀ F) ω ω' =
      ∑ Sg ∈ Q.powerset, (-1 : ℂ) ^ Sg.card *
        addD D E₀ F Q (sel (fun j => decide (j ∈ Sg)) ω ω') (sel (fun j => decide (j ∈ Sg)) ω' ω) := by
  rw [swapDiff_unionFun]
  refine sum_congr rfl fun Sg _ => ?_
  congr 1
  unfold addD
  refine sum_congr rfl fun I hI => ?_
  have hIQ := mem_powerset.1 hI
  rw [neg_one_pow_sdiff hIQ]
  congr 2
  unfold unionSet
  congr 1
  · congr 1
    refine biUnion_congr rfl fun a _ => ?_
    by_cases h : a ∈ Sg <;> simp [sel, h]
  · refine biUnion_congr rfl fun j hj => ?_
    have hjQ := hIQ hj
    by_cases h : j ∈ Sg <;> simp [sel, h, hjQ]

lemma normSq_sum_le {κ : Type*} (s : Finset κ) (z : κ → ℂ) :
    Complex.normSq (∑ i ∈ s, z i) ≤ s.card * ∑ i ∈ s, Complex.normSq (z i) := by
  rw [Complex.normSq_eq_norm_sq]
  simp_rw [Complex.normSq_eq_norm_sq]
  calc ‖∑ i ∈ s, z i‖ ^ 2 ≤ (∑ i ∈ s, ‖z i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ _ := sq_sum_le_card_mul_sum_sq

lemma normSq_addD_le (D : ∀ a, Ω a → Finset V) (E₀ : Finset V) {F : Finset V → ℂ}
    (hF : ∀ X, ‖F X‖ ≤ 1) (Q : Finset ι) (ω₁ ω₂ : ∀ i, Ω i) :
    Complex.normSq (addD D E₀ F Q ω₁ ω₂) ≤ 4 ^ Q.card := by
  have h : ‖addD D E₀ F Q ω₁ ω₂‖ ≤ 2 ^ Q.card := by
    unfold addD
    refine (norm_sum_le _ _).trans ?_
    calc ∑ I ∈ Q.powerset, ‖(-1 : ℂ) ^ (Q \ I).card *
          F (E₀ ∪ univ.biUnion (fun a => D a (ω₁ a)) ∪ I.biUnion (fun j => D j (ω₂ j)))‖
        ≤ ∑ _I ∈ Q.powerset, (1 : ℝ) := sum_le_sum fun I _ => by
          rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]; exact hF _
      _ = 2 ^ Q.card := by rw [sum_const, card_powerset]; simp
  rw [Complex.normSq_eq_norm_sq, show (4 : ℝ) ^ Q.card = (2 ^ Q.card) ^ 2 by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

/-- `E2 |Δ_Q φ|² ≤ 4^{|Q|} E2 |addD|²` (Cauchy–Schwarz over orientations and swap invariance). -/
lemma E2_swapDiff_le (ρ : PW Ω) (D : ∀ a, Ω a → Finset V) (E₀ : Finset V) (F : Finset V → ℂ)
    (Q : Finset ι) :
    ρ.E2 (fun ω ω' => Complex.normSq (swapDiff Q (unionFun D E₀ F) ω ω')) ≤
      4 ^ Q.card * ρ.E2 (fun ω ω' => Complex.normSq (addD D E₀ F Q ω ω')) := by
  have hpt : ∀ ω ω', Complex.normSq (swapDiff Q (unionFun D E₀ F) ω ω') ≤
      2 ^ Q.card * ∑ Sg ∈ Q.powerset, Complex.normSq (addD D E₀ F Q
        (sel (fun j => decide (j ∈ Sg)) ω ω') (sel (fun j => decide (j ∈ Sg)) ω' ω)) := by
    intro ω ω'
    rw [swapDiff_eq_addD]
    refine (normSq_sum_le _ _).trans ?_
    rw [card_powerset]
    push_cast
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun Sg _ => ?_) (by positivity)
    rw [Complex.normSq_mul, Complex.normSq_eq_norm_sq ((-1 : ℂ) ^ Sg.card)]
    simp
  have hmono : ∀ {g h : (∀ i, Ω i) → (∀ i, Ω i) → ℝ}, (∀ ω ω', g ω ω' ≤ h ω ω') →
      ρ.E2 g ≤ ρ.E2 h := fun hgh =>
    ρ.E_mono fun ω => ρ.E_mono fun ω' => hgh ω ω'
  refine (hmono hpt).trans (le_of_eq ?_)
  have hsum : ρ.E2 (fun ω ω' => 2 ^ Q.card * ∑ Sg ∈ Q.powerset, Complex.normSq (addD D E₀ F Q
        (sel (fun j => decide (j ∈ Sg)) ω ω') (sel (fun j => decide (j ∈ Sg)) ω' ω))) =
      2 ^ Q.card * ∑ Sg ∈ Q.powerset, ρ.E2 (fun ω ω' => Complex.normSq (addD D E₀ F Q
        (sel (fun j => decide (j ∈ Sg)) ω ω') (sel (fun j => decide (j ∈ Sg)) ω' ω))) := by
    rw [← ρ.E2_sum]
    simp only [PW.E2, PW.E, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun ω _ => sum_congr rfl fun ω' _ => sum_congr rfl fun _ _ => by ring
  rw [hsum]
  simp_rw [ρ.E2_sel_swap (fun j => decide (_ ∈ _))
    (fun ω₁ ω₂ => Complex.normSq (addD D E₀ F Q ω₁ ω₂))]
  rw [sum_const, card_powerset, nsmul_eq_mul]
  push_cast
  rw [← mul_assoc, ← mul_pow]
  norm_num

/-- **S14** (abstract): the tail of `φ = F(E₀ ∪ ⋃_a D_a)` above order `k`. -/
theorem swap_tail (ρ : PW Ω) (D : ∀ a, Ω a → Finset V) (E₀ : Finset V) {F : Finset V → ℂ}
    (hF : ∀ X, ‖F X‖ ≤ 1) {R k : ℕ} (hR : 1 ≤ R) (hRk : R ≤ k) (good : (∀ i, Ω i) → Prop)
    [DecidablePred good] {B δ : ℝ} (hB0 : 0 ≤ B)
    (hgood : ∀ ω, good ω → ∑ Q ∈ powersetCard R (univ : Finset ι),
      ρ.E (fun ω' => Complex.normSq (∑ I ∈ Q.powerset, (-1 : ℂ) ^ (Q \ I).card *
        F (E₀ ∪ univ.biUnion (fun a => D a (ω a)) ∪ I.biUnion (fun j => D j (ω' j))))) ≤ B)
    (hbad : ρ.E (fun ω => if good ω then 0 else 1) ≤ δ) :
    ρ.tail k (unionFun D E₀ F) ≤
      ((R : ℝ) / k) ^ R * (1 / 2) ^ R * (4 ^ R * (B + ((Fintype.card ι).choose R : ℝ) * 4 ^ R * δ)) := by
  refine (ρ.tail_le_swaps hR hRk _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set h : (∀ i, Ω i) → ℝ := fun ω => ∑ Q ∈ powersetCard R (univ : Finset ι),
    ρ.E (fun ω' => Complex.normSq (addD D E₀ F Q ω ω'))
  have h1 : ∑ Q ∈ powersetCard R (univ : Finset ι),
      ρ.E2 (fun ω ω' => Complex.normSq (swapDiff Q (unionFun D E₀ F) ω ω')) ≤ 4 ^ R * ρ.E h := by
    calc _ ≤ ∑ Q ∈ powersetCard R (univ : Finset ι),
          4 ^ R * ρ.E2 (fun ω ω' => Complex.normSq (addD D E₀ F Q ω ω')) :=
          sum_le_sum fun Q hQ => by
            have := E2_swapDiff_le ρ D E₀ F Q
            rwa [(mem_powersetCard.1 hQ).2] at this
      _ = 4 ^ R * ρ.E h := by
          rw [← mul_sum]; congr 1
          simp only [h, PW.E2]
          rw [ρ.E_sum]
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hbound : ∀ ω, h ω ≤ (if good ω then B else 0) +
      ((Fintype.card ι).choose R : ℝ) * 4 ^ R * (if good ω then 0 else 1) := by
    intro ω
    split_ifs with hg
    · simp only [mul_zero, add_zero, h]
      refine le_of_eq_of_le ?_ (hgood ω hg)
      refine sum_congr rfl fun Q _ => ?_
      rfl
    · simp only [zero_add, mul_one, h]
      calc ∑ Q ∈ powersetCard R (univ : Finset ι), ρ.E (fun ω' => Complex.normSq (addD D E₀ F Q ω ω'))
          ≤ ∑ _Q ∈ powersetCard R (univ : Finset ι), (4 : ℝ) ^ R := sum_le_sum fun Q hQ => by
            refine le_trans (ρ.E_mono (h := fun _ => (4 : ℝ) ^ R) fun ω' => ?_) (le_of_eq (ρ.E_const _))
            have := normSq_addD_le D E₀ hF Q ω ω'
            rwa [(mem_powersetCard.1 hQ).2] at this
        _ = _ := by rw [sum_const, card_powersetCard, card_univ, nsmul_eq_mul]
  refine (ρ.E_mono hbound).trans ?_
  rw [ρ.E_add, show (fun ω => ((Fintype.card ι).choose R : ℝ) * 4 ^ R * (if good ω then 0 else 1)) =
    fun ω => ((Fintype.card ι).choose R : ℝ) * 4 ^ R * (if good ω then (0 : ℝ) else 1) from rfl]
  have hB : ρ.E (fun ω => if good ω then B else 0) ≤ max B 0 := by
    refine le_trans (ρ.E_mono (h := fun _ => max B 0) fun ω => ?_) (le_of_eq (ρ.E_const _))
    split_ifs <;> simp
  have hc : ρ.E (fun ω => ((Fintype.card ι).choose R : ℝ) * 4 ^ R * (if good ω then (0 : ℝ) else 1)) =
      ((Fintype.card ι).choose R : ℝ) * 4 ^ R * ρ.E (fun ω => if good ω then (0 : ℝ) else 1) := by
    simp only [PW.E, smul_eq_mul, mul_sum]; exact sum_congr rfl fun ω _ => by ring
  rw [hc]
  rw [max_eq_left hB0] at hB
  have := mul_le_mul_of_nonneg_left hbad (show (0 : ℝ) ≤ ((Fintype.card ι).choose R : ℝ) * 4 ^ R by
    positivity)
  linarith

end CriticalCounting.Walks.Prop31.Scale
