import CritFPTAS.SCClkSibMajN_bad_ll_arm
import CritFPTAS.SCClkSibMajN_bad_ll_ser
import CritFPTAS.SCClkSibMajN_bad_ll_phi
import CritFPTAS.SCClkSibMajN_bad_ll_tj

/-!
# BAD-L helper (private split of `bad_ll`): dyadic blocks and the per-pair terms

`L⁺ − L^{+,gg} ≤ Σ_k ε C_R² Σ_{σ₁,σ₂} (εC_A)^{|σ₁|+|σ₂|} Σ_{s₁,s₂} τ`, `τ` the record expectation of
the matched product of two dyadic main blocks (pathpairs.tex "A failed test": "Use the expected row
sum (armbad) on an arm failing a test and the pointwise maximum (armmax) on the other").
AI work, not human-reviewed.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace CritFPTAS
namespace SCClkSib
namespace SM

open Finset SimpleGraph SCClkRows SCClkRows.NP

/-! ## Dyadic blocks -/

/-- The main lengths `m ≤ N` of dyadic scale `2^q`. -/
def badllBlk (N q : ℕ) : Finset ℕ := (range (N + 1)).filter (fun m => dyScale m = 2 ^ q)

theorem badll_mem_blk {N q m : ℕ} : m ∈ badllBlk N q ↔ m ≤ N ∧ Nat.log 2 m = q := by
  unfold badllBlk dyScale
  rw [mem_filter, mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, Nat.pow_right_injective (le_refl 2) h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h2]⟩

theorem badll_sum_blocks (N : ℕ) (g : ℕ → ℝ) :
    ∑ m ∈ range (N + 1), g m = ∑ q ∈ range (N + 1), ∑ m ∈ badllBlk N q, g m := by
  have h := Finset.sum_fiberwise_of_maps_to (s := range (N + 1)) (t := range (N + 1))
    (g := fun m => Nat.log 2 m) (fun m hm => by
      rw [mem_range] at hm ⊢
      exact lt_of_le_of_lt (Nat.log_le_self 2 m) hm) g
  rw [← h]
  refine sum_congr rfl fun q _ => sum_congr ?_ fun _ _ => rfl
  ext m
  rw [badll_mem_blk, mem_filter, mem_range, Nat.lt_succ_iff]

theorem badll_blk_lt {N q m : ℕ} (h : m ∈ badllBlk N q) : m < 2 ^ (q + 1) := by
  rw [badll_mem_blk] at h
  rw [← h.2]
  exact Nat.lt_pow_succ_log_self (by norm_num) m

theorem badll_blk_pos {N q m : ℕ} (h : m ∈ badllBlk N q) (hm : 1 ≤ m) : 2 ^ q ≤ m := by
  rw [badll_mem_blk] at h
  rw [← h.2]
  exact Nat.pow_log_le_self 2 (by omega)

/-! ## Reshaping the matched-pair functional -/

section reshape

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (T : Finset V) (b : V → ℝ) (α δ : ℝ) (d : ℕ) (j : ℕ)

/-- The record expectation of the product of two dyadic main blocks. -/
def badllTau (f₁ f₂ : ℕ → List (Finset V) → List (ℕ × ℕ) → ℕ → V → ℝ) (k : ℕ)
    (σ₁ : List (ℕ × ℕ)) (q₁ : ℕ) (σ₂ : List (ℕ × ℕ)) (q₂ : ℕ) : ℝ :=
  ∑ r ∈ (rdM G T b δ j).recs k, (rdM G T b δ j).recordProb r *
    ∑ z, (∑ m ∈ badllBlk (Fintype.card V) q₁, f₁ k r σ₁ m z) *
      (∑ m ∈ badllBlk (Fintype.card V) q₂, f₂ k r σ₂ m z)

/-- The reshaped functional: `Σ_k ε C_R² Σ_{σ₁,σ₂} c^{|σ₁|}c^{|σ₂|} Σ_{q₁,q₂} τ`. -/
def badllR (f₁ f₂ : ℕ → List (Finset V) → List (ℕ × ℕ) → ℕ → V → ℝ) : ℝ :=
  ∑ k ∈ range (j + 1), (rdM G T b δ j).ε * (rdCR d ^ 2 *
    ∑ σ₁ ∈ rdnLSel (rdnLF δ j α) k, ∑ σ₂ ∈ rdnLSel (rdnLF δ j α) k,
      ((rdM G T b δ j).ε * rdCA d) ^ σ₁.length * ((rdM G T b δ j).ε * rdCA d) ^ σ₂.length *
        ∑ q₁ ∈ range (Fintype.card V + 1), ∑ q₂ ∈ range (Fintype.card V + 1),
          badllTau G T b δ j f₁ f₂ k σ₁ q₁ σ₂ q₂)

theorem badll_reshape_aux {ρ ι κ : Type*} (R : Finset ρ) (S : Finset ι) (Mm : Finset κ)
    (P : ρ → ℝ) (ε C : ℝ) (w : ι → ι → ℝ) (F : ρ → ι → κ → ι → κ → ℝ) :
    ∑ r ∈ R, P r * (ε * (C * ∑ σ₁ ∈ S, ∑ m₁ ∈ Mm, ∑ σ₂ ∈ S, ∑ m₂ ∈ Mm,
        w σ₁ σ₂ * F r σ₁ m₁ σ₂ m₂)) =
      ε * (C * ∑ σ₁ ∈ S, ∑ σ₂ ∈ S, w σ₁ σ₂ * ∑ m₁ ∈ Mm, ∑ m₂ ∈ Mm,
        ∑ r ∈ R, P r * F r σ₁ m₁ σ₂ m₂) := by
  simp only [mul_sum]
  calc ∑ r ∈ R, ∑ σ₁ ∈ S, ∑ m₁ ∈ Mm, ∑ σ₂ ∈ S, ∑ m₂ ∈ Mm, P r * (ε * (C * (w σ₁ σ₂ * F r σ₁ m₁ σ₂ m₂)))
      = ∑ σ₁ ∈ S, ∑ m₁ ∈ Mm, ∑ σ₂ ∈ S, ∑ m₂ ∈ Mm, ∑ r ∈ R,
          P r * (ε * (C * (w σ₁ σ₂ * F r σ₁ m₁ σ₂ m₂))) := by
        rw [sum_comm]
        refine sum_congr rfl fun σ₁ _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun m₁ _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun σ₂ _ => ?_
        rw [sum_comm]
    _ = ∑ σ₁ ∈ S, ∑ σ₂ ∈ S, ∑ m₁ ∈ Mm, ∑ m₂ ∈ Mm, ∑ r ∈ R,
          P r * (ε * (C * (w σ₁ σ₂ * F r σ₁ m₁ σ₂ m₂))) := by
        refine sum_congr rfl fun σ₁ _ => ?_
        rw [sum_comm]
    _ = _ := by
        refine sum_congr rfl fun σ₁ _ => sum_congr rfl fun σ₂ _ => sum_congr rfl fun m₁ _ =>
          sum_congr rfl fun m₂ _ => sum_congr rfl fun r _ => ?_
        ring

theorem badll_blocks2 (N : ℕ) (H : ℕ → ℕ → ℝ) :
    ∑ m₁ ∈ range (N + 1), ∑ m₂ ∈ range (N + 1), H m₁ m₂ =
      ∑ q₁ ∈ range (N + 1), ∑ q₂ ∈ range (N + 1),
        ∑ m₁ ∈ badllBlk N q₁, ∑ m₂ ∈ badllBlk N q₂, H m₁ m₂ := by
  have h1 : ∀ m₁, ∑ m₂ ∈ range (N + 1), H m₁ m₂ =
      ∑ q₂ ∈ range (N + 1), ∑ m₂ ∈ badllBlk N q₂, H m₁ m₂ := fun m₁ => badll_sum_blocks N _
  simp only [h1]
  rw [badll_sum_blocks N]
  refine sum_congr rfl fun q₁ _ => ?_
  exact sum_comm

theorem badll_tau_expand {ρ : Type*} (R : Finset ρ) (P : ρ → ℝ) (B₁ B₂ : Finset ℕ)
    (g₁ g₂ : ρ → ℕ → V → ℝ) :
    ∑ m₁ ∈ B₁, ∑ m₂ ∈ B₂, ∑ r ∈ R, P r * ∑ z, g₁ r m₁ z * g₂ r m₂ z =
      ∑ r ∈ R, P r * ∑ z, (∑ m ∈ B₁, g₁ r m z) * (∑ m ∈ B₂, g₂ r m z) := by
  simp only [Finset.sum_mul_sum]
  simp only [mul_sum]
  symm
  calc ∑ r ∈ R, ∑ z, ∑ m₁ ∈ B₁, ∑ m₂ ∈ B₂, P r * (g₁ r m₁ z * g₂ r m₂ z)
      = ∑ r ∈ R, ∑ m₁ ∈ B₁, ∑ m₂ ∈ B₂, ∑ z, P r * (g₁ r m₁ z * g₂ r m₂ z) := by
        refine sum_congr rfl fun r _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun m₁ _ => ?_
        rw [sum_comm]
    _ = ∑ m₁ ∈ B₁, ∑ m₂ ∈ B₂, ∑ r ∈ R, ∑ z, P r * (g₁ r m₁ z * g₂ r m₂ z) := by
        rw [sum_comm]
        refine sum_congr rfl fun m₁ _ => ?_
        rw [sum_comm]

theorem badll_reshape (f₁ f₂ : ℕ → List (Finset V) → List (ℕ × ℕ) → ℕ → V → ℝ) :
    badllN G T b α δ d j (fun k r σ₁ m₁ σ₂ m₂ z => f₁ k r σ₁ m₁ z * f₂ k r σ₂ m₂ z) =
      badllR G T b α δ d j f₁ f₂ := by
  unfold badllN badllR badllTau
  refine sum_congr rfl fun k _ => ?_
  rw [badll_reshape_aux (Mm := range (Fintype.card V + 1))
    (w := fun σ₁ σ₂ => ((rdM G T b δ j).ε * rdCA d) ^ σ₁.length *
      ((rdM G T b δ j).ε * rdCA d) ^ σ₂.length)
    (F := fun r σ₁ m₁ σ₂ m₂ => ∑ z, f₁ k r σ₁ m₁ z * f₂ k r σ₂ m₂ z)]
  refine congrArg _ (congrArg _ (sum_congr rfl fun σ₁ _ => sum_congr rfl fun σ₂ _ => ?_))
  congr 1
  rw [badll_blocks2]
  refine sum_congr rfl fun q₁ _ => sum_congr rfl fun q₂ _ => ?_
  exact badll_tau_expand _ _ _ _ (fun r m z => f₁ k r σ₁ m z) (fun r m z => f₂ k r σ₂ m z)

end reshape

/-! ## Weighted regions and the factorized bound -/

section regions

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (T : Finset V) (b : V → ℝ) (α δ : ℝ) (d : ℕ) (j : ℕ)

/-- `badllR` with a weight `ω(k,σ₁,q₁,σ₂,q₂)` on each pair term (a region indicator). -/
def badllRw (f₁ f₂ : ℕ → List (Finset V) → List (ℕ × ℕ) → ℕ → V → ℝ)
    (ω : ℕ → List (ℕ × ℕ) → ℕ → List (ℕ × ℕ) → ℕ → ℝ) : ℝ :=
  ∑ k ∈ range (j + 1), (rdM G T b δ j).ε * (rdCR d ^ 2 *
    ∑ σ₁ ∈ rdnLSel (rdnLF δ j α) k, ∑ σ₂ ∈ rdnLSel (rdnLF δ j α) k,
      ((rdM G T b δ j).ε * rdCA d) ^ σ₁.length * ((rdM G T b δ j).ε * rdCA d) ^ σ₂.length *
        ∑ q₁ ∈ range (Fintype.card V + 1), ∑ q₂ ∈ range (Fintype.card V + 1),
          ω k σ₁ q₁ σ₂ q₂ * badllTau G T b δ j f₁ f₂ k σ₁ q₁ σ₂ q₂)

variable {G T b α δ d j}

theorem badllR_eq_Rw (f₁ f₂ : ℕ → List (Finset V) → List (ℕ × ℕ) → ℕ → V → ℝ) :
    badllR G T b α δ d j f₁ f₂ = badllRw G T b α δ d j f₁ f₂ (fun _ _ _ _ _ => 1) := by
  unfold badllR badllRw; simp only [one_mul]

theorem badllRw_add (f₁ f₂ : ℕ → List (Finset V) → List (ℕ × ℕ) → ℕ → V → ℝ)
    (ω₁ ω₂ : ℕ → List (ℕ × ℕ) → ℕ → List (ℕ × ℕ) → ℕ → ℝ) :
    badllRw G T b α δ d j f₁ f₂ (fun k σ₁ q₁ σ₂ q₂ => ω₁ k σ₁ q₁ σ₂ q₂ + ω₂ k σ₁ q₁ σ₂ q₂) =
      badllRw G T b α δ d j f₁ f₂ ω₁ + badllRw G T b α δ d j f₁ f₂ ω₂ := by
  unfold badllRw
  simp only [add_mul, sum_add_distrib, mul_add]

theorem badllTau_nonneg (hb : ∀ v, 0 ≤ b v) (hδ : 0 ≤ δ)
    {f₁ f₂ : ℕ → List (Finset V) → List (ℕ × ℕ) → ℕ → V → ℝ}
    (h₁ : ∀ k r σ m z, 0 ≤ f₁ k r σ m z) (h₂ : ∀ k r σ m z, 0 ≤ f₂ k r σ m z)
    (k : ℕ) (σ₁ : List (ℕ × ℕ)) (q₁ : ℕ) (σ₂ : List (ℕ × ℕ)) (q₂ : ℕ) :
    0 ≤ badllTau G T b δ j f₁ f₂ k σ₁ q₁ σ₂ q₂ := by
  have hM : (rdM G T b δ j).Valid := rdM_valid hb hδ j
  unfold badllTau
  exact sum_nonneg fun r _ => mul_nonneg (SCClock.ClockData.recordProb_nonneg hM r)
    (sum_nonneg fun z _ => mul_nonneg (sum_nonneg fun m _ => h₁ _ _ _ _ _)
      (sum_nonneg fun m _ => h₂ _ _ _ _ _))

theorem badllRw_mono (hb : ∀ v, 0 ≤ b v) (hδ : 0 ≤ δ)
    {f₁ f₂ : ℕ → List (Finset V) → List (ℕ × ℕ) → ℕ → V → ℝ}
    (h₁ : ∀ k r σ m z, 0 ≤ f₁ k r σ m z) (h₂ : ∀ k r σ m z, 0 ≤ f₂ k r σ m z)
    {ω ω' : ℕ → List (ℕ × ℕ) → ℕ → List (ℕ × ℕ) → ℕ → ℝ}
    (hω : ∀ k σ₁ q₁ σ₂ q₂, ω k σ₁ q₁ σ₂ q₂ ≤ ω' k σ₁ q₁ σ₂ q₂) :
    badllRw G T b α δ d j f₁ f₂ ω ≤ badllRw G T b α δ d j f₁ f₂ ω' := by
  have hε : 0 ≤ (rdM G T b δ j).ε := (rd_eps_facts hδ j).2.1
  have hc : 0 ≤ (rdM G T b δ j).ε * rdCA d := mul_nonneg hε (by linarith [one_le_rdCA d])
  unfold badllRw
  refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (sum_le_sum fun σ₁ _ => sum_le_sum fun σ₂ _ => mul_le_mul_of_nonneg_left
      (sum_le_sum fun q₁ _ => sum_le_sum fun q₂ _ => mul_le_mul_of_nonneg_right (hω _ _ _ _ _)
        (badllTau_nonneg hb hδ h₁ h₂ _ _ _ _ _)) (by positivity)) (sq_nonneg _)) hε

/-- Swapping the two arms. -/
theorem badllRw_swap (f₁ f₂ : ℕ → List (Finset V) → List (ℕ × ℕ) → ℕ → V → ℝ)
    (ω : ℕ → List (ℕ × ℕ) → ℕ → List (ℕ × ℕ) → ℕ → ℝ) :
    badllRw G T b α δ d j f₁ f₂ ω =
      badllRw G T b α δ d j f₂ f₁ (fun k σ₂ q₂ σ₁ q₁ => ω k σ₁ q₁ σ₂ q₂) := by
  unfold badllRw
  refine sum_congr rfl fun k _ => ?_
  refine congrArg (fun z : ℝ => (_ : ℝ) * z) ?_
  refine congrArg (fun z : ℝ => (_ : ℝ) * z) ?_
  rw [sum_comm]
  refine sum_congr rfl fun σ₂ _ => sum_congr rfl fun σ₁ _ => ?_
  refine congrArg₂ (fun a b : ℝ => a * b) (mul_comm _ _) ?_
  rw [sum_comm]
  apply Finset.sum_congr rfl
  intro q₂ _
  apply Finset.sum_congr rfl
  intro q₁ _
  refine congrArg (fun z : ℝ => ω k σ₁ q₁ σ₂ q₂ * z) ?_
  unfold badllTau
  refine sum_congr rfl fun r _ => ?_
  refine congrArg (fun z : ℝ => (_ : ℝ) * z) ?_
  exact sum_congr rfl fun z _ => mul_comm _ _

/-- **The factorized bound**: per-term `ω τ ≤ F₁(σ₁) F₂(σ₂) K(q₁,q₂)` with prefix sums `≤ P₁, P₂`
and kernel sums `≤ K_m` give `≤ C_R² P₁ P₂ K_m` (`Σ_k ε ≤ δ ≤ 1`). -/
theorem badllRw_le (hb : ∀ v, 0 ≤ b v) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {f₁ f₂ : ℕ → List (Finset V) → List (ℕ × ℕ) → ℕ → V → ℝ}
    {ω : ℕ → List (ℕ × ℕ) → ℕ → List (ℕ × ℕ) → ℕ → ℝ}
    (F₁ F₂ : ℕ → List (ℕ × ℕ) → ℝ) (K : ℕ → ℕ → ℕ → ℝ) {P₁ P₂ Km : ℝ}
    (hF₁ : ∀ k σ, 0 ≤ F₁ k σ) (hF₂ : ∀ k σ, 0 ≤ F₂ k σ) (hK : ∀ k q₁ q₂, 0 ≤ K k q₁ q₂)
    (hτ : ∀ k ∈ range (j + 1), ∀ σ₁ ∈ rdnLSel (rdnLF δ j α) k, ∀ σ₂ ∈ rdnLSel (rdnLF δ j α) k,
      ∀ q₁ ∈ range (Fintype.card V + 1), ∀ q₂ ∈ range (Fintype.card V + 1),
        ω k σ₁ q₁ σ₂ q₂ * badllTau G T b δ j f₁ f₂ k σ₁ q₁ σ₂ q₂ ≤ F₁ k σ₁ * F₂ k σ₂ * K k q₁ q₂)
    (hP₁ : ∀ k ∈ range (j + 1), ∑ σ ∈ rdnLSel (rdnLF δ j α) k,
      ((rdM G T b δ j).ε * rdCA d) ^ σ.length * F₁ k σ ≤ P₁)
    (hP₂ : ∀ k ∈ range (j + 1), ∑ σ ∈ rdnLSel (rdnLF δ j α) k,
      ((rdM G T b δ j).ε * rdCA d) ^ σ.length * F₂ k σ ≤ P₂)
    (hKm : ∀ k ∈ range (j + 1), ∑ q₁ ∈ range (Fintype.card V + 1),
      ∑ q₂ ∈ range (Fintype.card V + 1), K k q₁ q₂ ≤ Km) :
    badllRw G T b α δ d j f₁ f₂ ω ≤ rdCR d ^ 2 * (P₁ * P₂ * Km) := by
  have hε : 0 ≤ (rdM G T b δ j).ε := (rd_eps_facts hδ j).2.1
  have hc : 0 ≤ (rdM G T b δ j).ε * rdCA d := mul_nonneg hε (by linarith [one_le_rdCA d])
  set c := (rdM G T b δ j).ε * rdCA d
  set N := Fintype.card V
  have hstep : ∀ k ∈ range (j + 1),
      rdCR d ^ 2 * ∑ σ₁ ∈ rdnLSel (rdnLF δ j α) k, ∑ σ₂ ∈ rdnLSel (rdnLF δ j α) k,
        c ^ σ₁.length * c ^ σ₂.length * ∑ q₁ ∈ range (N + 1), ∑ q₂ ∈ range (N + 1),
          ω k σ₁ q₁ σ₂ q₂ * badllTau G T b δ j f₁ f₂ k σ₁ q₁ σ₂ q₂ ≤
        rdCR d ^ 2 * (P₁ * P₂ * Km) := by
    intro k hk
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have hS₁ : 0 ≤ ∑ σ ∈ rdnLSel (rdnLF δ j α) k, c ^ σ.length * F₁ k σ :=
      sum_nonneg fun σ _ => mul_nonneg (by positivity) (hF₁ k σ)
    have hS₂ : 0 ≤ ∑ σ ∈ rdnLSel (rdnLF δ j α) k, c ^ σ.length * F₂ k σ :=
      sum_nonneg fun σ _ => mul_nonneg (by positivity) (hF₂ k σ)
    have hSK : 0 ≤ ∑ q₁ ∈ range (N + 1), ∑ q₂ ∈ range (N + 1), K k q₁ q₂ :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => hK _ _ _
    calc ∑ σ₁ ∈ rdnLSel (rdnLF δ j α) k, ∑ σ₂ ∈ rdnLSel (rdnLF δ j α) k,
          c ^ σ₁.length * c ^ σ₂.length * ∑ q₁ ∈ range (N + 1), ∑ q₂ ∈ range (N + 1),
            ω k σ₁ q₁ σ₂ q₂ * badllTau G T b δ j f₁ f₂ k σ₁ q₁ σ₂ q₂
        ≤ ∑ σ₁ ∈ rdnLSel (rdnLF δ j α) k, ∑ σ₂ ∈ rdnLSel (rdnLF δ j α) k,
          c ^ σ₁.length * c ^ σ₂.length * ∑ q₁ ∈ range (N + 1), ∑ q₂ ∈ range (N + 1),
            F₁ k σ₁ * F₂ k σ₂ * K k q₁ q₂ :=
          sum_le_sum fun σ₁ h1 => sum_le_sum fun σ₂ h2 => mul_le_mul_of_nonneg_left
            (sum_le_sum fun q₁ hq₁ => sum_le_sum fun q₂ hq₂ => hτ k hk σ₁ h1 σ₂ h2 q₁ hq₁ q₂ hq₂)
            (by positivity)
      _ = (∑ σ ∈ rdnLSel (rdnLF δ j α) k, c ^ σ.length * F₁ k σ) *
            (∑ σ ∈ rdnLSel (rdnLF δ j α) k, c ^ σ.length * F₂ k σ) *
            ∑ q₁ ∈ range (N + 1), ∑ q₂ ∈ range (N + 1), K k q₁ q₂ := by
          rw [sum_mul_sum, sum_mul]
          refine sum_congr rfl fun σ₁ _ => ?_
          rw [sum_mul]
          refine sum_congr rfl fun σ₂ _ => ?_
          simp only [mul_sum]
          refine sum_congr rfl fun q₁ _ => sum_congr rfl fun q₂ _ => ?_
          ring
      _ ≤ P₁ * P₂ * Km := by
          have h1 := hP₁ k hk
          have h2 := hP₂ k hk
          have h3 := hKm k hk
          have hP₁0 : 0 ≤ P₁ := hS₁.trans h1
          have hP₂0 : 0 ≤ P₂ := hS₂.trans h2
          calc _ ≤ P₁ * P₂ * ∑ q₁ ∈ range (N + 1), ∑ q₂ ∈ range (N + 1), K k q₁ q₂ :=
                mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 hS₂ hP₁0) hSK
            _ ≤ P₁ * P₂ * Km := mul_le_mul_of_nonneg_left h3 (mul_nonneg hP₁0 hP₂0)
  unfold badllRw
  have hKe : ((j : ℝ) + 1) * (rdM G T b δ j).ε ≤ 1 := by
    have := rdM_Keps (G := G) (T := T) (b := b) hδ j
    push_cast at this; linarith
  have hQ0 : 0 ≤ rdCR d ^ 2 * (P₁ * P₂ * Km) := by
    obtain ⟨k0, hk0⟩ : ∃ k0, k0 ∈ range (j + 1) := ⟨0, by simp⟩
    have hS₁ : 0 ≤ ∑ σ ∈ rdnLSel (rdnLF δ j α) k0, c ^ σ.length * F₁ k0 σ :=
      sum_nonneg fun σ _ => mul_nonneg (by positivity) (hF₁ k0 σ)
    have hS₂ : 0 ≤ ∑ σ ∈ rdnLSel (rdnLF δ j α) k0, c ^ σ.length * F₂ k0 σ :=
      sum_nonneg fun σ _ => mul_nonneg (by positivity) (hF₂ k0 σ)
    have hSK : 0 ≤ ∑ q₁ ∈ range (N + 1), ∑ q₂ ∈ range (N + 1), K k0 q₁ q₂ :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => hK _ _ _
    have := mul_nonneg (mul_nonneg (hS₁.trans (hP₁ k0 hk0)) (hS₂.trans (hP₂ k0 hk0)))
      (hSK.trans (hKm k0 hk0))
    positivity
  calc ∑ k ∈ range (j + 1), (rdM G T b δ j).ε * (rdCR d ^ 2 *
        ∑ σ₁ ∈ rdnLSel (rdnLF δ j α) k, ∑ σ₂ ∈ rdnLSel (rdnLF δ j α) k,
          c ^ σ₁.length * c ^ σ₂.length * ∑ q₁ ∈ range (N + 1), ∑ q₂ ∈ range (N + 1),
            ω k σ₁ q₁ σ₂ q₂ * badllTau G T b δ j f₁ f₂ k σ₁ q₁ σ₂ q₂)
      ≤ ∑ k ∈ range (j + 1), (rdM G T b δ j).ε * (rdCR d ^ 2 * (P₁ * P₂ * Km)) :=
        sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hstep k hk) hε
    _ = ((j : ℝ) + 1) * (rdM G T b δ j).ε * (rdCR d ^ 2 * (P₁ * P₂ * Km)) := by
        rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ 1 * (rdCR d ^ 2 * (P₁ * P₂ * Km)) := mul_le_mul_of_nonneg_right hKe hQ0
    _ = _ := one_mul _

end regions

end SM
end SCClkSib
end CritFPTAS
