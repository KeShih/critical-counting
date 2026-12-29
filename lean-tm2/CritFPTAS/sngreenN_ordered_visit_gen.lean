/-
Node file for obligation `sngreen`, node [IM-ORD-GEN] `ordered_visit_gen`.

Proves `ordered_visit_gen_of`, the hypothesis form of the frozen statement of `ordered_visit_gen`
(`SCGreenNodes.lean`), with signature copied verbatim from the stub in
`frozen-snapshots/sngreen/PlanCheck.lean`. The two explicit hypotheses are, verbatim, the frozen
statements of the nodes [IM-ORD-PRE] `ordered_prefix_le` and [IM-SUFFIX] `sublist_le_suffix_sum`
("may assume" in the design report). `ordered_visit_gen_proof` is the same theorem under the name
requested by the parallel proving plan.

Reuse: `Walks.suffix_start` (WalksT4), `Walks.singleton_live` (WalksPorts), `Walks.mem_liveSet`
(WalksModel), `SCGreen.PrefixDom`, `SCGreen.chainW` (SCGreenDefs), `Finset.mul_sum`,
`Finset.sum_le_sum`, `Finset.filter_true_of_mem`.
-/
import CritFPTAS.SCGreenDefs

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCGreen

open Finset Walks SimpleGraph

section inter

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

open Classical in
theorem ordered_visit_gen_of
    (h_ordered_prefix_le : ∀ (a : V) (k : ℕ) (ys : Fin (k + 1) → V),
      ∑ τ ∈ (liveSet G a).filter
          (fun τ => τ.head? = some (ys (Fin.last k)) ∧ (List.ofFn ys).Sublist τ.reverse),
        ((d : ℝ)⁻¹) ^ (τ.length - 1) ≤ chainW G d a (k + 1) ys)
    (h_sublist_le_suffix_sum : ∀ (a : V) (L : Finset (List V)), L ⊆ liveSet G a →
      ∀ (μ : List V → ℝ), (∀ l ∈ L, 0 ≤ μ l) → ∀ (k : ℕ) (zs : Fin (k + 1) → V),
        ∑ l ∈ L, μ l * (if (List.ofFn zs).Sublist l.reverse then 1 else 0) ≤
          ∑ τ ∈ (liveSet G a).filter
              (fun τ => τ.head? = some (zs (Fin.last k)) ∧ (List.ofFn zs).Sublist τ.reverse),
            ∑ l ∈ L.filter (fun l => τ <:+ l), μ l)
    (hd : 1 ≤ d) {a : V} {L : Finset (List V)} {μ : List V → ℝ} {c : ℝ}
    (hL : PrefixDom G d a L μ c) {k : ℕ} (ys : Fin k → V) :
    ∑ l ∈ L, μ l * (if (List.ofFn ys).Sublist l.reverse then 1 else 0) ≤
      c * chainW G d a k ys := by
  obtain ⟨hc, hLlive, hμ, hpre⟩ := hL
  cases k with
  | zero =>
    -- `k = 0`: the empty visit list is a sublist of every display, so the left side is the total
    -- mass, i.e. the prefix-extension mass of `[a]`, which is at most `c · d^0 = c`.
    have hfilt : L.filter (fun l => [a] <:+ l) = L :=
      Finset.filter_true_of_mem fun l hl => suffix_start ((mem_liveSet G).1 (hLlive hl))
    have h0 := hpre [a] (singleton_live (G := G) a)
    rw [hfilt] at h0
    have hlhs : ∑ l ∈ L, μ l * (if (List.ofFn ys).Sublist l.reverse then (1 : ℝ) else 0) =
        ∑ l ∈ L, μ l := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [if_pos (by simp)]
      ring
    rw [hlhs]
    simpa [chainW] using h0
  | succ k =>
    -- `k + 1`: pass to the prefixes ending at the last visit ([IM-SUFFIX]), bound each prefix
    -- extension mass by prefix domination, and sum the prefix weights ([IM-ORD-PRE]).
    calc ∑ l ∈ L, μ l * (if (List.ofFn ys).Sublist l.reverse then 1 else 0)
        ≤ ∑ τ ∈ (liveSet G a).filter
              (fun τ => τ.head? = some (ys (Fin.last k)) ∧ (List.ofFn ys).Sublist τ.reverse),
            ∑ l ∈ L.filter (fun l => τ <:+ l), μ l :=
          h_sublist_le_suffix_sum a L hLlive μ hμ k ys
      _ ≤ ∑ τ ∈ (liveSet G a).filter
              (fun τ => τ.head? = some (ys (Fin.last k)) ∧ (List.ofFn ys).Sublist τ.reverse),
            c * ((d : ℝ)⁻¹) ^ (τ.length - 1) :=
          Finset.sum_le_sum fun τ hτ => hpre τ (Finset.mem_filter.1 hτ).1
      _ = c * ∑ τ ∈ (liveSet G a).filter
              (fun τ => τ.head? = some (ys (Fin.last k)) ∧ (List.ofFn ys).Sublist τ.reverse),
            ((d : ℝ)⁻¹) ^ (τ.length - 1) := by
          rw [Finset.mul_sum]
      _ ≤ c * chainW G d a (k + 1) ys :=
          mul_le_mul_of_nonneg_left (h_ordered_prefix_le a k ys) hc

open Classical in
/-- **[IM-ORD-GEN]** in the form requested by the parallel proving plan: the frozen statement of
`ordered_visit_gen`, under the frozen statements of [IM-ORD-PRE] `ordered_prefix_le` and
[IM-SUFFIX] `sublist_le_suffix_sum` as explicit hypotheses (same type as `ordered_visit_gen_of`). -/
theorem ordered_visit_gen_proof
    (h_ordered_prefix_le : ∀ (a : V) (k : ℕ) (ys : Fin (k + 1) → V),
      ∑ τ ∈ (liveSet G a).filter
          (fun τ => τ.head? = some (ys (Fin.last k)) ∧ (List.ofFn ys).Sublist τ.reverse),
        ((d : ℝ)⁻¹) ^ (τ.length - 1) ≤ chainW G d a (k + 1) ys)
    (h_sublist_le_suffix_sum : ∀ (a : V) (L : Finset (List V)), L ⊆ liveSet G a →
      ∀ (μ : List V → ℝ), (∀ l ∈ L, 0 ≤ μ l) → ∀ (k : ℕ) (zs : Fin (k + 1) → V),
        ∑ l ∈ L, μ l * (if (List.ofFn zs).Sublist l.reverse then 1 else 0) ≤
          ∑ τ ∈ (liveSet G a).filter
              (fun τ => τ.head? = some (zs (Fin.last k)) ∧ (List.ofFn zs).Sublist τ.reverse),
            ∑ l ∈ L.filter (fun l => τ <:+ l), μ l)
    (hd : 1 ≤ d) {a : V} {L : Finset (List V)} {μ : List V → ℝ} {c : ℝ}
    (hL : PrefixDom G d a L μ c) {k : ℕ} (ys : Fin k → V) :
    ∑ l ∈ L, μ l * (if (List.ofFn ys).Sublist l.reverse then 1 else 0) ≤
      c * chainW G d a k ys :=
  ordered_visit_gen_of h_ordered_prefix_le h_sublist_le_suffix_sum hd hL ys

end inter

end SCGreen
end CritFPTAS
