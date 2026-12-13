import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The normalized Ising partition function on weighted multigraphs

This file sets up the objects used in Section 1.1 ("An exact reduction to a subcubic graph") of
*Critical Ising and Hard-Core Counting: compact self-contained proof*.  The paper uses the
normalized partition function
$$ Z_I(G) = \mathbb{E}_{\sigma} \prod_{e = uv} (1 + t_e \sigma_u \sigma_v), $$
the expectation being over independent fair `±1` spins `σ`.

We formalize:

* `spin : Bool → ℝ`, the `±1` value of a Boolean (`true ↦ 1`, `false ↦ -1`); a spin configuration
  on a vertex type `V` is a function `σ : V → Bool`, and the expectation over independent fair spins
  is `(2 ^ |V|)⁻¹ * ∑ σ : V → Bool, _`.
* `WeightedMultigraph V E`: a finite edge-weighted multigraph with vertex type `V`, edge type `E`,
  endpoint maps `fst snd : E → V` and parameters `t : E → ℝ`.  Parallel edges are allowed (several
  edges may have the same endpoints), and loops are allowed (`fst e = snd e`); a loop contributes
  the factor `1 + t e`, because `σ_u ^ 2 = 1`.
* `WeightedMultigraph.Z`: the normalized partition function of a weighted multigraph.
* `WeightedMultigraph.degree`: the degree of a vertex (a loop counts twice).
* `ZSimple G t`: the normalized partition function of a `SimpleGraph` with parameters
  `t : Sym2 V → ℝ` on its edges, and `WeightedMultigraph.ofSimpleGraph G t`, the same graph viewed as
  a weighted multigraph with edge type `G.edgeSet` (each edge oriented by an arbitrary choice of
  representative).  The two partition functions agree (`WeightedMultigraph.Z_ofSimpleGraph`), and
  so do the degrees (`WeightedMultigraph.degree_ofSimpleGraph`).

Deviation from the paper's wording: the paper writes the partition function as an expectation; here
it is written as the normalized finite sum, which is the same number.  Spins are encoded by Booleans.
-/

noncomputable section

open Finset

namespace CriticalCounting.Ising

/-- The `±1` spin of a Boolean: `true ↦ 1`, `false ↦ -1`. -/
def spin (b : Bool) : ℝ := if b then 1 else -1

@[simp] lemma spin_true : spin true = 1 := rfl

@[simp] lemma spin_false : spin false = -1 := rfl

lemma spin_mul_self (b : Bool) : spin b * spin b = 1 := by
  cases b <;> norm_num [spin]

lemma spin_mul_spin_of_ne {a b : Bool} (h : a ≠ b) : spin a * spin b = -1 := by
  cases a <;> cases b <;> simp_all [spin]

/-- An internal factor with parameter `1` is `2 · 1[σ_i = σ_j]`. -/
lemma one_add_spin_mul_spin (a b : Bool) : 1 + spin a * spin b = if a = b then 2 else 0 := by
  cases a <;> cases b <;> norm_num [spin]

/-- A finite edge-weighted multigraph: vertex type `V`, edge type `E`, endpoint maps `fst`, `snd`
and edge parameters `t`.  Parallel edges and loops are allowed. -/
structure WeightedMultigraph (V E : Type*) where
  /-- The first endpoint of an edge. -/
  fst : E → V
  /-- The second endpoint of an edge. -/
  snd : E → V
  /-- The edge parameter `t_e`. -/
  t : E → ℝ

namespace WeightedMultigraph

variable {V E : Type*} (H : WeightedMultigraph V E)

/-- The factor `1 + t_e σ_u σ_v` contributed by the edge `e = uv` under the configuration `σ`. -/
def edgeFactor (σ : V → Bool) (e : E) : ℝ :=
  1 + H.t e * spin (σ (H.fst e)) * spin (σ (H.snd e))

/-- A multigraph is loopless if no edge has equal endpoints. -/
def IsLoopless : Prop := ∀ e, H.fst e ≠ H.snd e

section Degree

variable [Fintype E] [DecidableEq V]

/-- The degree of a vertex: the number of edge-ends at it (a loop counts twice). -/
def degree (x : V) : ℕ := #{e | H.fst e = x} + #{e | H.snd e = x}

lemma degree_eq_sum (x : V) :
    H.degree x = ∑ e, ((if H.fst e = x then 1 else 0) + (if H.snd e = x then 1 else 0)) := by
  rw [degree, card_filter, card_filter, sum_add_distrib]

end Degree

/-- A loop contributes the factor `1 + t_e`. -/
lemma edgeFactor_of_fst_eq_snd (σ : V → Bool) {e : E} (he : H.fst e = H.snd e) :
    H.edgeFactor σ e = 1 + H.t e := by
  rw [edgeFactor, he, mul_assoc, spin_mul_self, mul_one]

variable [Fintype V] [DecidableEq V] [Fintype E]

/-- The normalized Ising partition function
`Z = 𝔼_σ ∏_e (1 + t_e σ_{fst e} σ_{snd e}) = 2^{-|V|} ∑_σ ∏_e (1 + t_e σ_{fst e} σ_{snd e})`. -/
def Z : ℝ := ((2 : ℝ) ^ Fintype.card V)⁻¹ * ∑ σ : V → Bool, ∏ e, H.edgeFactor σ e

end WeightedMultigraph

section SimpleGraph

variable {V : Type*}

/-- The spin product `σ_u σ_v` of an unordered pair `s(u, v)`. -/
def pairSpin (σ : V → Bool) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v => spin (σ u) * spin (σ v), fun _ _ => mul_comm _ _⟩

@[simp] lemma pairSpin_mk (σ : V → Bool) (u v : V) :
    pairSpin σ s(u, v) = spin (σ u) * spin (σ v) := rfl

lemma mk_out_fst_out_snd (e : Sym2 V) : s(e.out.1, e.out.2) = e := e.out_eq

lemma pairSpin_eq_out (σ : V → Bool) (e : Sym2 V) :
    pairSpin σ e = spin (σ e.out.1) * spin (σ e.out.2) := by
  conv_lhs => rw [← mk_out_fst_out_snd e]
  rfl

variable (G : SimpleGraph V)

/-- The two chosen endpoints of an edge of a simple graph are distinct. -/
lemma edge_out_fst_ne_out_snd (e : G.edgeSet) : e.1.out.1 ≠ e.1.out.2 := by
  have h : G.Adj e.1.out.1 e.1.out.2 := by
    rw [← SimpleGraph.mem_edgeSet, mk_out_fst_out_snd]
    exact e.2
  exact h.ne

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- The normalized Ising partition function of a simple graph `G` with edge parameters
`t : Sym2 V → ℝ` (only the values on `G.edgeFinset` matter):
`Z_I(G) = 2^{-|V|} ∑_σ ∏_{e = uv ∈ E(G)} (1 + t_e σ_u σ_v)`. -/
def ZSimple (t : Sym2 V → ℝ) : ℝ :=
  ((2 : ℝ) ^ Fintype.card V)⁻¹ * ∑ σ : V → Bool, ∏ e ∈ G.edgeFinset, (1 + t e * pairSpin σ e)

namespace WeightedMultigraph

/-- A simple graph with parameters `t` as a weighted multigraph: the edge type is `G.edgeSet`, and
each edge `e` is oriented as `(e.out.1, e.out.2)` (an arbitrary choice of representative). -/
def ofSimpleGraph (t : Sym2 V → ℝ) : WeightedMultigraph V G.edgeSet where
  fst e := e.1.out.1
  snd e := e.1.out.2
  t e := t e.1

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma ofSimpleGraph_isLoopless (t : Sym2 V → ℝ) : (ofSimpleGraph G t).IsLoopless :=
  fun e => edge_out_fst_ne_out_snd G e

/-- The multigraph and simple-graph partition functions agree. -/
theorem Z_ofSimpleGraph (t : Sym2 V → ℝ) : (ofSimpleGraph G t).Z = ZSimple G t := by
  unfold Z ZSimple
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_subtype G.edgeFinset (fun e => SimpleGraph.mem_edgeFinset)
    (fun e => 1 + t e * pairSpin σ e)]
  refine Finset.prod_congr rfl fun e _ => ?_
  simp only [edgeFactor, ofSimpleGraph, pairSpin_eq_out, mul_assoc]

/-- The degree of a vertex in `ofSimpleGraph G t` is its degree in `G`. -/
theorem degree_ofSimpleGraph (t : Sym2 V → ℝ) (v : V) :
    (ofSimpleGraph G t).degree v = G.degree v := by
  rw [degree_eq_sum, ← G.card_incidenceFinset_eq_degree, G.incidenceFinset_eq_filter, card_filter,
    Finset.sum_subtype G.edgeFinset (fun e => SimpleGraph.mem_edgeFinset)
      (fun e => if v ∈ e then 1 else 0)]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hne := edge_out_fst_ne_out_snd G e
  have hmem : v ∈ e.1 ↔ v = e.1.out.1 ∨ v = e.1.out.2 := by
    conv_lhs => rw [← mk_out_fst_out_snd e.1]
    exact Sym2.mem_iff
  simp only [ofSimpleGraph, hmem]
  by_cases h1 : e.1.out.1 = v <;> by_cases h2 : e.1.out.2 = v
  · exact absurd (h1.trans h2.symm) hne
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2, Ne.symm h1, Ne.symm h2]

end WeightedMultigraph

end SimpleGraph

end CriticalCounting.Ising
