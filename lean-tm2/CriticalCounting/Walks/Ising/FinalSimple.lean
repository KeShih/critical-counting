import CriticalCounting.Walks.Ising.Final
import Mathlib.Data.List.ProdSigma

/-!
# Walks/Ising/FinalSimple: Theorem 1.1(1) (accuracy) for simple graphs

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), opening
paragraph and Theorem 1.1:

> Let `G` be a finite simple graph on `n` vertices, of maximum degree at most a fixed `Δ ≥ 3`.
> Write `d = Δ − 1`. We approximate ... `Z_I(G) = E_σ ∏_{uv ∈ E(G)} (1 + t_uv σ_u σ_v)` ...
> **Theorem 1.1.** For `0 < ε < 1`, the following deterministic algorithms return `Ẑ` with
> `|Ẑ/Z − 1| ≤ ε`. 1. For rational `|t_e| ≤ 1/d` of either sign, the time for `Z_I` is polynomial
> in the input length and `1/ε`.

The algorithm `isingSimple G t Δ ε` (`FinalDefs.lean`) lists the edges of `G` as the pairs
`u < v` with `G.Adj u v` (`simpleEdges G`) and runs `isingAlg` on the resulting rational
multigraph `simpleGraphQ G t`.

## Main results

* `nodup_simpleEdges`, `mem_simpleEdges`: the edge list has no repetitions and consists of the
  pairs `u < v` with `G.Adj u v`.
* `prod_simpleEdges`, `sum_simpleEdges`: products and sums over the listed edges are products and
  sums over `G.edgeFinset` (via `(u, v) ↦ s(u, v)`).
* `Z_simpleGraphQ`: `Z_I` of the listed multigraph is `ZSimple G t`.
* `degree_simpleGraphQ`: its degrees are the degrees of `G`.
* **`isingSimple_correct`**: for a simple graph on `Fin n` with decidable adjacency, every degree at
  most `Δ`, `3 ≤ Δ`, rational `|t_e| ≤ 1/(Δ−1)` on the edges and `0 < ε < 1`:
  `0 < ZSimple G t` and `|isingSimple G t Δ ε / ZSimple G t − 1| ≤ ε`.
  `isingSimple_correct_of_maxDegree` assumes `G.maxDegree ≤ Δ` instead.

## Deviations

* The edge parameters are a function `t : Sym2 (Fin n) → ℚ`; only its values on edges are used and
  constrained (as in `ZSimple`).
-/

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Ising

open CriticalCounting.Ising CriticalCounting.Ising.Proposal WeightedMultigraph

namespace Final

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

theorem simpleEdges_eq : simpleEdges G =
    (List.finRange n ×ˢ List.finRange n).filter fun p => decide (p.1 < p.2 ∧ G.Adj p.1 p.2) :=
  rfl

theorem nodup_simpleEdges : (simpleEdges G).Nodup := by
  rw [simpleEdges_eq]
  exact ((List.nodup_finRange n).product (List.nodup_finRange n)).filter _

theorem mem_simpleEdges (p : Fin n × Fin n) : p ∈ simpleEdges G ↔ p.1 < p.2 ∧ G.Adj p.1 p.2 := by
  obtain ⟨u, v⟩ := p
  rw [simpleEdges_eq, List.mem_filter, List.mem_product]
  simp [List.mem_finRange]

/-- The listed edges are the pairs `u < v` with `G.Adj u v`. -/
theorem toFinset_simpleEdges :
    (simpleEdges G).toFinset = univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ G.Adj p.1 p.2 := by
  ext p
  rw [List.mem_toFinset, mem_simpleEdges, mem_filter]
  simp

/-- Ordered pairs `u < v` and unordered edges correspond. -/
theorem prod_pairs_eq {M : Type*} [CommMonoid M] (f : Fin n × Fin n → M) (F : Sym2 (Fin n) → M)
    (hf : ∀ p : Fin n × Fin n, p.1 < p.2 → G.Adj p.1 p.2 → f p = F s(p.1, p.2)) :
    ∏ p ∈ univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ G.Adj p.1 p.2), f p =
      ∏ e ∈ G.edgeFinset, F e := by
  refine Finset.prod_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    rw [mem_filter] at hp
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact hp.2.2
  · intro p hp q hq h
    rw [mem_filter] at hp hq
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso
      have := hp.2.1
      have := hq.2.1
      rw [h1] at hp
      rw [← h2] at hq
      exact absurd (hp.2.1.trans hq.2.1) (lt_irrefl _)
  · intro e he
    induction e using Sym2.ind with
    | mk x y =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      rcases lt_or_gt_of_ne he.ne with hxy | hxy
      · exact ⟨(x, y), mem_filter.2 ⟨mem_univ _, hxy, he⟩, rfl⟩
      · exact ⟨(y, x), mem_filter.2 ⟨mem_univ _, hxy, he.symm⟩, Sym2.eq_swap⟩
  · intro p hp
    rw [mem_filter] at hp
    exact hf p hp.2.1 hp.2.2

/-- **Products over the listed edges are products over `G.edgeFinset`.** -/
theorem prod_simpleEdges {M : Type*} [CommMonoid M] (f : Fin n × Fin n → M)
    (F : Sym2 (Fin n) → M)
    (hf : ∀ p : Fin n × Fin n, p.1 < p.2 → G.Adj p.1 p.2 → f p = F s(p.1, p.2)) :
    ∏ k : Fin (simpleEdges G).length, f (simpleEdges G)[k] = ∏ e ∈ G.edgeFinset, F e := by
  rw [← prod_pairs_eq G f F hf, ← toFinset_simpleEdges, List.prod_toFinset _ (nodup_simpleEdges G)]
  exact Fin.prod_univ_fun_getElem (simpleEdges G) f

/-- **Sums over the listed edges are sums over `G.edgeFinset`.** -/
theorem sum_simpleEdges (f : Fin n × Fin n → ℕ) (F : Sym2 (Fin n) → ℕ)
    (hf : ∀ p : Fin n × Fin n, p.1 < p.2 → G.Adj p.1 p.2 → f p = F s(p.1, p.2)) :
    ∑ k : Fin (simpleEdges G).length, f (simpleEdges G)[k] = ∑ e ∈ G.edgeFinset, F e := by
  have h := prod_simpleEdges G (M := Multiplicative ℕ) (fun p => Multiplicative.ofAdd (f p))
    (fun e => Multiplicative.ofAdd (F e)) (fun p h1 h2 => by rw [hf p h1 h2])
  have h' := congrArg Multiplicative.toAdd h
  rw [toAdd_prod, toAdd_prod] at h'
  simpa using h'

variable (t : Sym2 (Fin n) → ℚ)

/-- `Z_I` of the listed multigraph is the simple-graph partition function. -/
theorem Z_simpleGraphQ : (simpleGraphQ G t).toReal.Z = ZSimple G (fun e => (t e : ℝ)) := by
  unfold WeightedMultigraph.Z ZSimple
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  refine prod_simpleEdges G
    (fun p => 1 + (t s(p.1, p.2) : ℝ) * spin (σ p.1) * spin (σ p.2))
    (fun e => 1 + (t e : ℝ) * pairSpin σ e) fun p _ _ => ?_
  simp only [pairSpin_mk, mul_assoc]

/-- The degrees of the listed multigraph are the degrees of `G`. -/
theorem degree_simpleGraphQ (v : Fin n) : (simpleGraphQ G t).toReal.degree v = G.degree v := by
  rw [degree_eq_sum, ← G.card_incidenceFinset_eq_degree, G.incidenceFinset_eq_filter, card_filter]
  refine sum_simpleEdges G
    (fun p => (if p.1 = v then 1 else 0) + (if p.2 = v then 1 else 0))
    (fun e => if v ∈ e then 1 else 0) fun p hlt _ => ?_
  have hne : p.1 ≠ p.2 := hlt.ne
  simp only [Sym2.mem_iff]
  by_cases h1 : p.1 = v <;> by_cases h2 : p.2 = v
  · exact absurd (h1.trans h2.symm) hne
  · simp [h1, h2]
  · simp [h1, h2, Ne.symm h1]
  · simp [h1, h2, Ne.symm h1, Ne.symm h2]

/-- **Theorem 1.1(1), accuracy, for simple graphs.** For a simple graph on `Fin n` with decidable
adjacency and every degree at most `Δ`, `3 ≤ Δ`, rational parameters with `|t_e| ≤ 1/(Δ−1)` on the
edges, and `0 < ε < 1`, the algorithm `isingSimple` returns `Ẑ` with `|Ẑ / Z_I(G) − 1| ≤ ε`. -/
theorem isingSimple_correct {Δ : ℕ} (hΔ : 3 ≤ Δ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (ht : ∀ e ∈ G.edgeSet, |t e| ≤ 1 / ((Δ - 1 : ℕ) : ℚ)) {ε : ℚ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 < ZSimple G (fun e => (t e : ℝ)) ∧
      |((isingSimple G t Δ ε : ℚ) : ℝ) / ZSimple G (fun e => (t e : ℝ)) - 1| ≤ ε := by
  have ht' : ∀ k, |(simpleGraphQ G t).t k| ≤ 1 / ((Δ - 1 : ℕ) : ℚ) := by
    intro k
    have hk := (mem_simpleEdges G _).1 (List.getElem_mem k.2)
    exact ht _ hk.2
  have hdeg' : ∀ v, (simpleGraphQ G t).toReal.degree v ≤ Δ := fun v => by
    rw [degree_simpleGraphQ]; exact hdeg v
  rw [← Z_simpleGraphQ]
  exact isingAlg_correct_of_degree (simpleGraphQ G t) hΔ ht' hdeg' hε0 hε1

/-- Theorem 1.1(1), accuracy, for simple graphs with `G.maxDegree ≤ Δ`. -/
theorem isingSimple_correct_of_maxDegree {Δ : ℕ} (hΔ : 3 ≤ Δ) (hdeg : G.maxDegree ≤ Δ)
    (ht : ∀ e ∈ G.edgeSet, |t e| ≤ 1 / ((Δ - 1 : ℕ) : ℚ)) {ε : ℚ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 < ZSimple G (fun e => (t e : ℝ)) ∧
      |((isingSimple G t Δ ε : ℚ) : ℝ) / ZSimple G (fun e => (t e : ℝ)) - 1| ≤ ε :=
  isingSimple_correct G t hΔ (fun v => (G.degree_le_maxDegree v).trans hdeg) ht hε0 hε1

end Final

end CriticalCounting.Walks.Ising
