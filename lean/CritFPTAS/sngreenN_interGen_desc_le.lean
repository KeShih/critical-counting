import CritFPTAS.SCGreenDefs

/-!
# SC-GREEN node [IM-REP-GEN] `interGen_desc_le` (node file of `sngreen`, report §11.5 row 9)

Proves `interGen_desc_le_of`, the hypothesis form of the frozen statement of `interGen_desc_le`
(`SCGreenNodes.lean`, v2), with signature copied verbatim from the stub in
`frozen-snapshots/sngreen/PlanCheck.lean`. The two explicit hypotheses are, verbatim, the frozen
statements of the assembled node [IM-ALL-GEN] `all_visit_gen` and of the leaf node [IM-COUNT]
`inter_desc_count` ("may assume" in the design report). `interGen_desc_le_proof` is the same
theorem under the name requested by the parallel proving plan.

Proof (clocks.md line 12, "For the `k`-th factorial moment sum over ordered `k`-tuples of distinct
visited vertices"): bound `(|l₁ ∩ l₂|)_k` by the number of injective common `k`-tuples
(`h_inter_desc_count`), bring `Σ_ys` outside, and for each `ys`:
* if `ys` is injective, the indicator of `∀ i, ys i ∈ l₁ ∧ ys i ∈ l₂` factors as
  `[∀ i, ys i ∈ l₁]·[∀ i, ys i ∈ l₂]`, the double sum factors (independence, `Finset.sum_mul_sum`),
  and `h_all_visit_gen` bounds each factor;
* otherwise the term is `0` and the right side is `≥ 0` (`chainW_nonneg`, `c₁, c₂ ≥ 0`).

Reuse: `SCGreen.interGen`, `SCGreen.PrefixDom`, `SCGreen.chainW`, `SCGreen.chainW_nonneg`
(SCGreenDefs); Mathlib `Finset.sum_mul_sum`, `Finset.mul_sum`, `Finset.sum_comm`,
`Finset.sum_le_sum`, `Finset.sum_eq_zero`, `Finset.sum_nonneg`, `mul_le_mul`,
`mul_le_mul_of_nonneg_left`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCGreen

open Finset Walks SimpleGraph DeletionTree

section inter

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

open Classical in
theorem interGen_desc_le_of
    (h_all_visit_gen : ∀ (a : V) (L : Finset (List V)) (μ : List V → ℝ) (c : ℝ),
      PrefixDom G d a L μ c → ∀ (k : ℕ) (ys : Fin k → V), Function.Injective ys →
        ∑ l ∈ L, μ l * (if ∀ i, ys i ∈ l then (1 : ℝ) else 0) ≤
          c * ∑ σ : Equiv.Perm (Fin k), chainW G d a k (ys ∘ σ))
    (h_inter_desc_count : ∀ (l₁ l₂ : List V) (k : ℕ),
      ((interCard l₁ l₂).descFactorial k : ℝ) ≤
        ∑ ys : Fin k → V,
          (if Function.Injective ys ∧ ∀ i, ys i ∈ l₁ ∧ ys i ∈ l₂ then (1 : ℝ) else 0))
    (hd : 1 ≤ d) {a b : V} {L₁ L₂ : Finset (List V)} {μ₁ μ₂ : List V → ℝ}
    {c₁ c₂ : ℝ} (h₁ : PrefixDom G d a L₁ μ₁ c₁) (h₂ : PrefixDom G d b L₂ μ₂ c₂) (k : ℕ) :
    interGen L₁ L₂ μ₁ μ₂ (fun m => (m.descFactorial k : ℝ)) ≤
      c₁ * c₂ * ∑ ys : Fin k → V, (∑ σ : Equiv.Perm (Fin k), chainW G d a k (ys ∘ σ)) *
        (∑ τ : Equiv.Perm (Fin k), chainW G d b k (ys ∘ τ)) := by
  have hμ₁ : ∀ l ∈ L₁, 0 ≤ μ₁ l := h₁.2.2.1
  have hμ₂ : ∀ l ∈ L₂, 0 ≤ μ₂ l := h₂.2.2.1
  -- the indicator of "all `ys i` lie in `l`", weighted by a law, has nonnegative total
  have hind : ∀ (L : Finset (List V)) (μ : List V → ℝ), (∀ l ∈ L, 0 ≤ μ l) → ∀ ys : Fin k → V,
      0 ≤ ∑ l ∈ L, μ l * (if ∀ i, ys i ∈ l then (1 : ℝ) else 0) := by
    intro L μ hμ ys
    refine Finset.sum_nonneg fun l hl => mul_nonneg (hμ l hl) ?_
    split_ifs <;> norm_num
  calc interGen L₁ L₂ μ₁ μ₂ (fun m => (m.descFactorial k : ℝ))
      ≤ ∑ l₁ ∈ L₁, ∑ l₂ ∈ L₂, μ₁ l₁ * μ₂ l₂ * ∑ ys : Fin k → V,
          (if Function.Injective ys ∧ ∀ i, ys i ∈ l₁ ∧ ys i ∈ l₂ then (1 : ℝ) else 0) := by
        unfold interGen
        refine Finset.sum_le_sum fun l₁ hl₁ => Finset.sum_le_sum fun l₂ hl₂ => ?_
        exact mul_le_mul_of_nonneg_left (h_inter_desc_count l₁ l₂ k)
          (mul_nonneg (hμ₁ l₁ hl₁) (hμ₂ l₂ hl₂))
    _ = ∑ ys : Fin k → V, ∑ l₁ ∈ L₁, ∑ l₂ ∈ L₂, μ₁ l₁ * μ₂ l₂ *
          (if Function.Injective ys ∧ ∀ i, ys i ∈ l₁ ∧ ys i ∈ l₂ then (1 : ℝ) else 0) := by
        simp_rw [Finset.mul_sum]
        conv_lhs => arg 2; ext l₁; rw [Finset.sum_comm]
        exact Finset.sum_comm
    _ ≤ ∑ ys : Fin k → V, c₁ * c₂ * ((∑ σ : Equiv.Perm (Fin k), chainW G d a k (ys ∘ σ)) *
          (∑ τ : Equiv.Perm (Fin k), chainW G d b k (ys ∘ τ))) := by
        refine Finset.sum_le_sum fun ys _ => ?_
        by_cases hinj : Function.Injective ys
        · -- injective tuple: the indicator factors, and so does the double sum (independence)
          have hsplit : ∀ l₁ l₂ : List V,
              (if Function.Injective ys ∧ ∀ i, ys i ∈ l₁ ∧ ys i ∈ l₂ then (1 : ℝ) else 0) =
                (if ∀ i, ys i ∈ l₁ then (1 : ℝ) else 0) *
                  (if ∀ i, ys i ∈ l₂ then (1 : ℝ) else 0) := by
            intro l₁ l₂
            by_cases h1 : ∀ i, ys i ∈ l₁
            · by_cases h2 : ∀ i, ys i ∈ l₂
              · rw [if_pos ⟨hinj, fun i => ⟨h1 i, h2 i⟩⟩, if_pos h1, if_pos h2, mul_one]
              · rw [if_neg (fun h => h2 fun i => (h.2 i).2), if_neg h2, mul_zero]
            · rw [if_neg (fun h => h1 fun i => (h.2 i).1), if_neg h1, zero_mul]
          calc ∑ l₁ ∈ L₁, ∑ l₂ ∈ L₂, μ₁ l₁ * μ₂ l₂ *
                (if Function.Injective ys ∧ ∀ i, ys i ∈ l₁ ∧ ys i ∈ l₂ then (1 : ℝ) else 0)
              = (∑ l₁ ∈ L₁, μ₁ l₁ * (if ∀ i, ys i ∈ l₁ then (1 : ℝ) else 0)) *
                  (∑ l₂ ∈ L₂, μ₂ l₂ * (if ∀ i, ys i ∈ l₂ then (1 : ℝ) else 0)) := by
                rw [Finset.sum_mul_sum]
                refine Finset.sum_congr rfl fun l₁ _ => Finset.sum_congr rfl fun l₂ _ => ?_
                rw [hsplit]
                ring
            _ ≤ (c₁ * ∑ σ : Equiv.Perm (Fin k), chainW G d a k (ys ∘ σ)) *
                  (c₂ * ∑ τ : Equiv.Perm (Fin k), chainW G d b k (ys ∘ τ)) :=
                mul_le_mul (h_all_visit_gen a L₁ μ₁ c₁ h₁ k ys hinj)
                  (h_all_visit_gen b L₂ μ₂ c₂ h₂ k ys hinj) (hind L₂ μ₂ hμ₂ ys)
                  (mul_nonneg h₁.1 (Finset.sum_nonneg fun σ _ => chainW_nonneg G d a k (ys ∘ σ)))
            _ = c₁ * c₂ * ((∑ σ : Equiv.Perm (Fin k), chainW G d a k (ys ∘ σ)) *
                  (∑ τ : Equiv.Perm (Fin k), chainW G d b k (ys ∘ τ))) := by ring
        · -- non-injective tuple: the term vanishes, the bound is nonnegative
          have h0 : ∑ l₁ ∈ L₁, ∑ l₂ ∈ L₂, μ₁ l₁ * μ₂ l₂ *
              (if Function.Injective ys ∧ ∀ i, ys i ∈ l₁ ∧ ys i ∈ l₂ then (1 : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero fun l₁ _ => Finset.sum_eq_zero fun l₂ _ => by
              rw [if_neg (fun h => hinj h.1), mul_zero]
          rw [h0]
          exact mul_nonneg (mul_nonneg h₁.1 h₂.1)
            (mul_nonneg (Finset.sum_nonneg fun σ _ => chainW_nonneg G d a k (ys ∘ σ))
              (Finset.sum_nonneg fun τ _ => chainW_nonneg G d b k (ys ∘ τ)))
    _ = c₁ * c₂ * ∑ ys : Fin k → V, (∑ σ : Equiv.Perm (Fin k), chainW G d a k (ys ∘ σ)) *
          (∑ τ : Equiv.Perm (Fin k), chainW G d b k (ys ∘ τ)) := by
        rw [Finset.mul_sum]

open Classical in
/-- **[IM-REP-GEN]** in the form requested by the parallel proving plan: the frozen statement of
`interGen_desc_le`, under the frozen statements of [IM-ALL-GEN] `all_visit_gen` and [IM-COUNT]
`inter_desc_count` as explicit hypotheses (same type as `interGen_desc_le_of`). -/
theorem interGen_desc_le_proof
    (h_all_visit_gen : ∀ (a : V) (L : Finset (List V)) (μ : List V → ℝ) (c : ℝ),
      PrefixDom G d a L μ c → ∀ (k : ℕ) (ys : Fin k → V), Function.Injective ys →
        ∑ l ∈ L, μ l * (if ∀ i, ys i ∈ l then (1 : ℝ) else 0) ≤
          c * ∑ σ : Equiv.Perm (Fin k), chainW G d a k (ys ∘ σ))
    (h_inter_desc_count : ∀ (l₁ l₂ : List V) (k : ℕ),
      ((interCard l₁ l₂).descFactorial k : ℝ) ≤
        ∑ ys : Fin k → V,
          (if Function.Injective ys ∧ ∀ i, ys i ∈ l₁ ∧ ys i ∈ l₂ then (1 : ℝ) else 0))
    (hd : 1 ≤ d) {a b : V} {L₁ L₂ : Finset (List V)} {μ₁ μ₂ : List V → ℝ}
    {c₁ c₂ : ℝ} (h₁ : PrefixDom G d a L₁ μ₁ c₁) (h₂ : PrefixDom G d b L₂ μ₂ c₂) (k : ℕ) :
    interGen L₁ L₂ μ₁ μ₂ (fun m => (m.descFactorial k : ℝ)) ≤
      c₁ * c₂ * ∑ ys : Fin k → V, (∑ σ : Equiv.Perm (Fin k), chainW G d a k (ys ∘ σ)) *
        (∑ τ : Equiv.Perm (Fin k), chainW G d b k (ys ∘ τ)) :=
  interGen_desc_le_of h_all_visit_gen h_inter_desc_count hd h₁ h₂ k

end inter

end SCGreen
end CritFPTAS
