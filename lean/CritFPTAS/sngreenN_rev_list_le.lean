import CritFPTAS.SCGreenRev

/-!
# SC-GREEN node [REV-LIST] `rev_list_le` (obligation `sngreen`)

Node proof of the frozen statement `CritFPTAS.SCGreen.rev_list_le` (`SCGreenNodes.lean` line 401,
section `rev`, frozen v2; design report `reports/SCGREEN-design.md` §11, row 18). Leaf node:
`may_assume` is empty and no hypothesis is added. `rev_list_le_proof` has, verbatim, the type of the
frozen statement (same section variables `{V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
(P : DirectedProblem V d)`, same binders); the assembler binds `rev_list_le := rev_list_le_proof P`
(the bare name is not declared here, so this file can be imported next to `SCGreenNodes` for a type
comparison).

Source (docstring of the frozen statement; forest.md §1): "Sum the exponential estimates over
lengths `t ≤ n` and the `O_d(n)` reversed starts". A live list `l = [v, u, …, root]` of length
`t + 2` reversed is `σ ++ [v]` with `σ = [root, …, u]` a live list of length `t + 1` of
`revProblem P h` from `u`; the map is injective.

Proof. Split the left sum into fibres of `key l = (head l, head (tail l))`
(`Finset.sum_fiberwise`, then `Fintype.sum_prod_type`) and compare fibre `(v, u)` with the term
`(v, u)` of the right side.
* If `P.GS.Adj v u` fails, the fibre is empty: a live list `v :: u :: rest` is a `G[S]`-chain, so
  its first two vertices are `G[S]`-adjacent (`rev_list_le_adj`).
* If `h : P.GS.Adj v u`, map `l = v :: u :: rest ↦ σ = (u :: rest).reverse = l.tail.reverse`.
  `σ` is live for `revProblem P ⟨h.1, h.2.2⟩` from `u` (`rev_list_le_mem`: the tail is live from
  the root, `isLive_reverse` reverses it, and each `G[S]`-edge of `σ` is an edge of
  `G[S ∖ {v}]` because `v ∉ u :: rest` by `Nodup`; `revProblem.G = P.G`,
  `revProblem.S = P.S.erase v` definitionally); its length is `t + 1`; the map is injective on the
  fibre (heads agree); and `l.reverse = σ ++ [v]` (`List.reverse_cons`) with
  `(d⁻¹)^(t+1) = d⁻¹ · (d⁻¹)^t`, so each term is matched with equality. The unmatched terms of the
  right side are `≥ 0` by `hΦ` (`Walks.sum_le_of_inj`, WalksCycleA).

Reuse: `SCGreen.isLive_reverse` (SCGreenRev), `SCGreen.revProblem` (SCGreenDefs),
`Walks.IsLive`, `Walks.liveSet`, `Walks.mem_liveSet` (WalksModel), `Walks.sum_le_of_inj`
(WalksCycleA), `DirectedProblem.GS` (ScaleLocal); Mathlib `Finset.sum_fiberwise`,
`Fintype.sum_prod_type`, `Finset.mul_sum`, `List.IsChain.imp_of_mem_imp`, `List.isChain_cons_cons`,
`List.nodup_cons`, `List.getLast?_cons_cons`, `List.reverse_cons`, `List.reverse_inj`.
Nothing new is defined.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCGreen

open Finset Walks SimpleGraph DeletionTree

section rev

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- A live list of length at least two from the root starts with a `G[S]`-edge. -/
lemma rev_list_le_adj {v u : V} {rest : List V} (hl : IsLive P.GS P.root (v :: u :: rest)) :
    P.GS.Adj v u :=
  (List.isChain_cons_cons.1 hl.2.2).1

/-- The reversed tail of a live list `v :: u :: rest` from the root is a live list of the reversed
problem `revProblem P ⟨h.1, h.2.2⟩` (root `u`, vertex set `S ∖ {v}`) from `u`. -/
lemma rev_list_le_mem {v u : V} {rest : List V} (hl : IsLive P.GS P.root (v :: u :: rest))
    (h : P.GS.Adj v u) :
    (u :: rest).reverse ∈ liveSet (revProblem P ⟨h.1, h.2.2⟩).GS u := by
  rw [mem_liveSet]
  have htail : IsLive P.GS P.root (u :: rest) :=
    ⟨by rw [← hl.1, List.getLast?_cons_cons], (List.nodup_cons.1 hl.2.1).2,
      (List.isChain_cons_cons.1 hl.2.2).2⟩
  have hrev : IsLive P.GS u (u :: rest).reverse := isLive_reverse htail rfl
  have hv : v ∉ u :: rest := (List.nodup_cons.1 hl.2.1).1
  refine ⟨hrev.1, hrev.2.1, hrev.2.2.imp_of_mem_imp ?_⟩
  intro a b ha hb hab
  have hav : a ≠ v := fun e => hv (by rw [← e]; exact List.mem_reverse.1 ha)
  have hbv : b ≠ v := fun e => hv (by rw [← e]; exact List.mem_reverse.1 hb)
  exact ⟨hab.1, Finset.mem_erase.2 ⟨hav, hab.2.1⟩, Finset.mem_erase.2 ⟨hbv, hab.2.2⟩⟩

/-- A list of length `t + 2` is `a :: b :: rest` with `rest` of length `t`. -/
lemma rev_list_le_cons {l : List V} {t : ℕ} (hl : l.length = t + 2) :
    ∃ a b rest, l = a :: b :: rest ∧ rest.length = t := by
  match l, hl with
  | a :: b :: rest, hl => exact ⟨a, b, rest, rfl, by simpa using hl⟩

/-- **[REV-LIST] List-level reversal** (frozen statement `rev_list_le`, `SCGreenNodes.lean`
line 401, verbatim type). Source (forest.md §1): "Sum the exponential estimates over lengths
`t ≤ n` and the `O_d(n)` reversed starts": a live list `l = [v, u, …, root]` of length `t+2`
reversed is `σ ++ [v]` with `σ = [root, …, u]` a live list of length `t+1` of `revProblem P h`
from `u`; the map is injective. -/
theorem rev_list_le_proof (Φ : List V → ℝ) (hΦ : ∀ l, 0 ≤ Φ l) (t : ℕ) :
    ∑ l ∈ (liveSet P.GS P.root).filter (fun l => l.length = t + 2),
        ((d : ℝ)⁻¹) ^ (t + 1) * Φ l.reverse ≤
      (d : ℝ)⁻¹ * ∑ v, ∑ u, (if h : P.GS.Adj v u then
        ∑ σ ∈ (liveSet (revProblem P ⟨h.1, h.2.2⟩).GS u).filter (fun σ => σ.length = t + 1),
          ((d : ℝ)⁻¹) ^ t * Φ (σ ++ [v]) else 0) := by
  have hdi : (0 : ℝ) ≤ (d : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  let key : List V → V × V := fun l => (l.headD P.root, l.tail.headD P.root)
  rw [← Finset.sum_fiberwise _ key, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  -- a list in the fibre `(v, u)` is `v :: u :: rest`, live from the root, with `|rest| = t`
  have hfib : ∀ l ∈ ((liveSet P.GS P.root).filter (fun l => l.length = t + 2)).filter
      (fun l => key l = (v, u)),
      ∃ rest, l = v :: u :: rest ∧ rest.length = t ∧ IsLive P.GS P.root (v :: u :: rest) := by
    intro l hl
    obtain ⟨⟨hlive, hlen⟩, hkey⟩ := by simpa only [Finset.mem_filter] using hl
    obtain ⟨a, b, rest, rfl, hrest⟩ := rev_list_le_cons hlen
    have hab : a = v ∧ b = u := by simpa [key] using hkey
    obtain ⟨rfl, rfl⟩ := hab
    exact ⟨rest, rfl, hrest, (mem_liveSet P.GS).1 hlive⟩
  by_cases h : P.GS.Adj v u
  · rw [dif_pos h, Finset.mul_sum]
    refine sum_le_of_inj (fun l => l.tail.reverse) ?_ ?_ ?_ ?_
    · intro σ _
      exact mul_nonneg hdi (mul_nonneg (pow_nonneg hdi _) (hΦ _))
    · intro l hl
      obtain ⟨rest, rfl, hrest, hlive⟩ := hfib l hl
      refine Finset.mem_filter.2 ⟨rev_list_le_mem P hlive h, ?_⟩
      simp [hrest]
    · intro l₁ h₁ l₂ h₂ e
      obtain ⟨r₁, rfl, -, -⟩ := hfib l₁ h₁
      obtain ⟨r₂, rfl, -, -⟩ := hfib l₂ h₂
      have e' : u :: r₁ = u :: r₂ := List.reverse_inj.1 e
      rw [e']
    · intro l hl
      obtain ⟨rest, rfl, -, -⟩ := hfib l hl
      refine le_of_eq ?_
      simp only [List.tail_cons, List.reverse_cons]
      ring
  · rw [dif_neg h, mul_zero]
    refine le_of_eq (Finset.sum_eq_zero fun l hl => ?_)
    obtain ⟨rest, -, -, hlive⟩ := hfib l hl
    exact absurd (rev_list_le_adj P hlive) h

end rev

end SCGreen
end CritFPTAS
