import CriticalCounting.Ising.Defs
import Mathlib.Data.Fintype.BigOperators

/-!
# The equality-port reduction for the Ising model

This file formalizes the exact reduction of Section 1.1 ("An exact reduction to a subcubic graph") of
*Critical Ising and Hard-Core Counting: compact self-contained proof*:

> Replace each original vertex by a path of `Δ` ports. Attach its incident edges to distinct ports,
> and give each internal path edge parameter `1`. The unused ports simply lack an external edge. In
> the normalized spin expectation, an internal factor is `1 + σ_i σ_j = 2·1[σ_i = σ_j]`. The `Δ − 1`
> equality factors multiply the probability that all `Δ` fair spins agree by its reciprocal.
> Conditional on agreement, the common spin is fair. ... Thus the expanded graph `G̃` has exactly
> the original normalized partition function. Its degree is at most three and its size is `O_Δ(n)`.

## Construction

For a weighted multigraph `H` on `V` with edge type `E`, a number of ports `Δ` and two port maps
`pf ps : E → Fin Δ` (the port of `fst e`, resp. `snd e`, used by the edge `e`), `H.expand Δ pf ps`
is the weighted multigraph with

* vertex type `V × Fin Δ` (the port `(v, i)` is the `i`-th port of `v`);
* edge type `(V × Fin (Δ - 1)) ⊕ E`: the internal edge `inl (v, i)` joins `(v, i)` and `(v, i + 1)`
  and has parameter `1`; the external edge `inr e` joins `(fst e, pf e)` and `(snd e, ps e)` and has
  parameter `t e`.

## Main results

* `WeightedMultigraph.Z_expand`: `(H.expand Δ pf ps).Z = H.Z` for **every** choice of port maps
  (distinctness of ports is not needed for this identity) and every `Δ`.
* `WeightedMultigraph.degree_expand_le`: if the edge-ends are attached to distinct ports (the map
  `endPort` from edge-ends `E ⊕ E` to ports is injective), every port has degree at most `3`.
* `WeightedMultigraph.expand_isLoopless`, `card_ports_expand`, `card_edges_expand`.
* For a simple graph `G` with all degrees `≤ Δ`: `portExpansion G t P` for a port assignment `P`
  (an injection of the incident edges of each vertex into `Fin Δ`; one exists by
  `nonempty_portAssignment`), with `Z_portExpansion` (`= ZSimple G t`),
  `degree_portExpansion_le` (`≤ 3`), and the packaged statement `exists_subcubic_expansion`.

Deviations from the paper's wording: the result `Z_expand` is stated for an arbitrary weighted
multigraph and arbitrary port maps; the paper's statement is the special case of a simple graph
with distinct ports (`Z_portExpansion`).  The size bound `O_Δ(n)` is made explicit: there are
`n Δ` ports and `n (Δ - 1) + |E|` edges.  The paper assumes `Δ ≥ 3`; no lower bound on `Δ` is
needed here.
-/

noncomputable section

open Finset

namespace CriticalCounting.Ising

namespace WeightedMultigraph

variable {V E : Type*}

/-- The lower port `(v, i)` of the internal edge indexed by `(v, i)`, `i < Δ - 1`. -/
def portLo {Δ : ℕ} (p : V × Fin (Δ - 1)) : V × Fin Δ :=
  (p.1, ⟨p.2, by have := p.2.isLt; omega⟩)

/-- The upper port `(v, i + 1)` of the internal edge indexed by `(v, i)`, `i < Δ - 1`. -/
def portHi {Δ : ℕ} (p : V × Fin (Δ - 1)) : V × Fin Δ :=
  (p.1, ⟨p.2 + 1, by have := p.2.isLt; omega⟩)

lemma portLo_injective {Δ : ℕ} : Function.Injective (portLo (V := V) (Δ := Δ)) := by
  rintro ⟨v, i⟩ ⟨w, j⟩ h
  simp only [portLo, Prod.mk.injEq, Fin.mk.injEq] at h
  exact Prod.ext h.1 (Fin.ext h.2)

lemma portHi_injective {Δ : ℕ} : Function.Injective (portHi (V := V) (Δ := Δ)) := by
  rintro ⟨v, i⟩ ⟨w, j⟩ h
  simp only [portHi, Prod.mk.injEq, Fin.mk.injEq, Nat.add_right_cancel_iff] at h
  exact Prod.ext h.1 (Fin.ext h.2)

lemma portLo_ne_portHi {Δ : ℕ} (p : V × Fin (Δ - 1)) : portLo p ≠ portHi p := by
  simp [portLo, portHi]

variable (H : WeightedMultigraph V E)

/-- The equality-port expansion of `H` with `Δ` ports per vertex and port maps `pf ps`. -/
def expand (Δ : ℕ) (pf ps : E → Fin Δ) :
    WeightedMultigraph (V × Fin Δ) ((V × Fin (Δ - 1)) ⊕ E) where
  fst := Sum.elim portLo fun e => (H.fst e, pf e)
  snd := Sum.elim portHi fun e => (H.snd e, ps e)
  t := Sum.elim (fun _ => 1) H.t

/-- The port at which an edge-end is attached: `inl e` is the `fst`-end and `inr e` the `snd`-end
of `e`. -/
def endPort {Δ : ℕ} (pf ps : E → Fin Δ) : E ⊕ E → V × Fin Δ :=
  Sum.elim (fun e => (H.fst e, pf e)) fun e => (H.snd e, ps e)

/-- If `H` is loopless, so is its expansion. -/
lemma expand_isLoopless (hH : H.IsLoopless) (Δ : ℕ) (pf ps : E → Fin Δ) :
    (H.expand Δ pf ps).IsLoopless := by
  rintro (p | e)
  · exact portLo_ne_portHi p
  · intro h
    exact hH e (congrArg Prod.fst h)

/-! ### The partition function is unchanged -/

section Z

variable [Fintype V] [DecidableEq V] [Fintype E]

/-- **Equality-port reduction.** The expanded multigraph has exactly the normalized partition
function of the original one, for any number of ports and any port maps. -/
theorem Z_expand (Δ : ℕ) (pf ps : E → Fin Δ) : (H.expand Δ pf ps).Z = H.Z := by
  rcases Nat.eq_zero_or_pos Δ with rfl | hΔ
  · -- With no ports there are no edges, and both sides equal `1`.
    have : IsEmpty E := ⟨fun e => (pf e).elim0⟩
    simp [Z]
  · -- Spin configurations on `V` lift to configurations constant on each port path.
    let ι : (V → Bool) → (V × Fin Δ → Bool) := fun σ p => σ p.1
    have hι : Function.Injective ι := fun σ σ' h => funext fun v => congrFun h (v, ⟨0, hΔ⟩)
    have key : ∑ σ : V → Bool, (2 : ℝ) ^ (Fintype.card V * (Δ - 1)) * ∏ e, H.edgeFactor σ e
        = ∑ τ : V × Fin Δ → Bool, ∏ e, (H.expand Δ pf ps).edgeFactor τ e := by
      refine Fintype.sum_of_injective ι hι _ _ (fun τ hτ => ?_) (fun σ => ?_)
      · -- A configuration that is not constant on some port path has a vanishing internal factor.
        obtain ⟨p, hp⟩ : ∃ p : V × Fin (Δ - 1), τ (portLo p) ≠ τ (portHi p) := by
          by_contra! h
          refine hτ ⟨fun v => τ (v, ⟨0, hΔ⟩), funext fun ⟨v, j⟩ => ?_⟩
          have hconst : ∀ (m : ℕ) (hm : m < Δ), τ (v, ⟨m, hm⟩) = τ (v, ⟨0, hΔ⟩) := by
            intro m
            induction m with
            | zero => intro _; rfl
            | succ m ih =>
              intro hm
              rw [← ih (by omega)]
              exact (h (v, ⟨m, by omega⟩)).symm
          exact (hconst j j.isLt).symm
        rw [Fintype.prod_sum_type, Finset.prod_eq_zero (Finset.mem_univ p), zero_mul]
        simp [edgeFactor, expand, spin_mul_spin_of_ne hp]
      · -- On a lifted configuration each internal factor is `2` and external factors are unchanged.
        rw [Fintype.prod_sum_type]
        have hint : ∏ p : V × Fin (Δ - 1), (H.expand Δ pf ps).edgeFactor (ι σ) (Sum.inl p)
            = 2 ^ (Fintype.card V * (Δ - 1)) := by
          simp [edgeFactor, expand, ι, portLo, portHi, spin_mul_self, one_add_one_eq_two]
        have hext : ∏ e, (H.expand Δ pf ps).edgeFactor (ι σ) (Sum.inr e)
            = ∏ e, H.edgeFactor σ e := rfl
        rw [hint, hext]
    unfold Z
    rw [← key, ← Finset.mul_sum, Fintype.card_prod, Fintype.card_fin, ← mul_assoc]
    congr 1
    obtain ⟨k, rfl⟩ : ∃ k, Δ = k + 1 := ⟨Δ - 1, by omega⟩
    rw [Nat.add_sub_cancel, mul_add, mul_one, pow_add]
    field_simp

end Z

/-! ### Degree and size -/

section Degree

variable [Fintype E] [DecidableEq V]

/-- An injective map hits each point at most once. -/
lemma sum_ite_eq_le_one {α β : Type*} [Fintype α] [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) (x : β) : ∑ a, (if f a = x then 1 else 0) ≤ 1 := by
  rw [← Finset.card_filter]
  refine Finset.card_le_one.mpr fun a ha b hb => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  exact hf (ha.trans hb.symm)

/-- **Degree bound.** If distinct edge-ends are attached to distinct ports, every port of the
expansion has degree at most `3`: at most two internal edges and at most one external edge. -/
theorem degree_expand_le [Fintype V] {Δ : ℕ} (pf ps : E → Fin Δ)
    (hinj : Function.Injective (H.endPort pf ps)) (x : V × Fin Δ) :
    (H.expand Δ pf ps).degree x ≤ 3 := by
  rw [degree_eq_sum, Fintype.sum_sum_type]
  have hint : ∑ p : V × Fin (Δ - 1),
      ((if portLo p = x then 1 else 0) + (if portHi p = x then 1 else 0)) ≤ 2 := by
    rw [sum_add_distrib]
    exact add_le_add (sum_ite_eq_le_one portLo_injective x) (sum_ite_eq_le_one portHi_injective x)
  have hext : ∑ e, ((if (H.fst e, pf e) = x then 1 else 0) +
      (if (H.snd e, ps e) = x then 1 else 0)) ≤ 1 := by
    have := sum_ite_eq_le_one hinj x
    rw [Fintype.sum_sum_type, ← sum_add_distrib] at this
    exact this
  exact (add_le_add hint hext).trans (by norm_num)

end Degree

/-- The number of ports is `n Δ`. -/
lemma card_ports_expand [Fintype V] (Δ : ℕ) :
    Fintype.card (V × Fin Δ) = Fintype.card V * Δ := by
  simp

/-- The number of edges of the expansion is `n (Δ - 1) + |E|`. -/
lemma card_edges_expand [Fintype V] [Fintype E] (Δ : ℕ) :
    Fintype.card ((V × Fin (Δ - 1)) ⊕ E) = Fintype.card V * (Δ - 1) + Fintype.card E := by
  simp

end WeightedMultigraph

/-! ### Specialization to simple graphs of maximum degree at most `Δ` -/

section SimpleGraph

open WeightedMultigraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A port assignment: for every vertex, an injection of its incident edges into the `Δ` ports. -/
abbrev PortAssignment (Δ : ℕ) := ∀ v, G.incidenceSet v ↪ Fin Δ

/-- A port assignment exists as soon as all degrees are at most `Δ`. -/
theorem nonempty_portAssignment {Δ : ℕ} (h : ∀ v, G.degree v ≤ Δ) :
    Nonempty (PortAssignment G Δ) :=
  ⟨fun v => (Function.Embedding.nonempty_of_card_le
    (by rw [G.card_incidenceSet_eq_degree, Fintype.card_fin]; exact h v)).some⟩

variable {G}

/-- The port of the first endpoint used by an edge. -/
def portFst {Δ : ℕ} (P : PortAssignment G Δ) (e : G.edgeSet) : Fin Δ :=
  P e.1.out.1 ⟨e.1, e.2, Sym2.out_fst_mem _⟩

/-- The port of the second endpoint used by an edge. -/
def portSnd {Δ : ℕ} (P : PortAssignment G Δ) (e : G.edgeSet) : Fin Δ :=
  P e.1.out.2 ⟨e.1, e.2, Sym2.out_snd_mem _⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma eq_of_port_eq {Δ : ℕ} (P : PortAssignment G Δ) {v w : V} {e e' : Sym2 V}
    (he : e ∈ G.incidenceSet v) (he' : e' ∈ G.incidenceSet w) (hvw : v = w)
    (h : P v ⟨e, he⟩ = P w ⟨e', he'⟩) : e = e' := by
  subst hvw
  exact congrArg Subtype.val ((P v).injective h)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- Under a port assignment, distinct edge-ends of a simple graph use distinct ports. -/
theorem endPort_injective {Δ : ℕ} (t : Sym2 V → ℝ) (P : PortAssignment G Δ) :
    Function.Injective ((ofSimpleGraph G t).endPort (portFst P) (portSnd P)) := by
  rintro (e | e) (e' | e') h <;>
    simp only [endPort, ofSimpleGraph, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, portFst,
      portSnd] at h
  · exact congrArg Sum.inl (Subtype.ext (eq_of_port_eq P _ _ h.1 h.2))
  · have hee : e = e' := Subtype.ext (eq_of_port_eq P _ _ h.1 h.2)
    subst hee
    exact absurd h.1 (edge_out_fst_ne_out_snd G e)
  · have hee : e = e' := Subtype.ext (eq_of_port_eq P _ _ h.1 h.2)
    subst hee
    exact absurd h.1.symm (edge_out_fst_ne_out_snd G e)
  · exact congrArg Sum.inr (Subtype.ext (eq_of_port_eq P _ _ h.1 h.2))

/-- The equality-port expansion `G̃` of a simple graph `G` with parameters `t`, for a port
assignment `P`: ports `V × Fin Δ`, internal path edges `(v, i) — (v, i + 1)` with parameter `1`,
and for each edge `e = uv` of `G` one external edge between a port of `u` and a port of `v` with
parameter `t e`; the ports used at each vertex are distinct. -/
def portExpansion (t : Sym2 V → ℝ) {Δ : ℕ} (P : PortAssignment G Δ) :
    WeightedMultigraph (V × Fin Δ) ((V × Fin (Δ - 1)) ⊕ G.edgeSet) :=
  (ofSimpleGraph G t).expand Δ (portFst P) (portSnd P)

/-- **Equality-port reduction (Section 1.1).** The expanded graph has exactly the original
normalized partition function. -/
theorem Z_portExpansion (t : Sym2 V → ℝ) {Δ : ℕ} (P : PortAssignment G Δ) :
    (portExpansion t P).Z = ZSimple G t := by
  rw [portExpansion, Z_expand, Z_ofSimpleGraph]

/-- **Degree bound (Section 1.1).** Every port of the expanded graph has degree at most three. -/
theorem degree_portExpansion_le (t : Sym2 V → ℝ) {Δ : ℕ} (P : PortAssignment G Δ)
    (x : V × Fin Δ) : (portExpansion t P).degree x ≤ 3 :=
  degree_expand_le _ _ _ (endPort_injective t P) x

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- The expanded graph is loopless. -/
theorem portExpansion_isLoopless (t : Sym2 V → ℝ) {Δ : ℕ} (P : PortAssignment G Δ) :
    (portExpansion t P).IsLoopless :=
  expand_isLoopless _ (ofSimpleGraph_isLoopless G t) _ _ _

variable (G)

/-- **Section 1.1, packaged.** If every vertex of `G` has degree at most `Δ`, there is a loopless
weighted multigraph on the `n Δ` ports `V × Fin Δ`, with `n (Δ - 1)` internal edges of parameter
`1` and one external edge of parameter `t e` for each edge `e` of `G`, whose normalized partition
function equals that of `G` and whose degrees are all at most three. -/
theorem exists_subcubic_expansion (t : Sym2 V → ℝ) {Δ : ℕ} (h : ∀ v, G.degree v ≤ Δ) :
    ∃ H : WeightedMultigraph (V × Fin Δ) ((V × Fin (Δ - 1)) ⊕ G.edgeSet),
      H.Z = ZSimple G t ∧ (∀ x, H.degree x ≤ 3) ∧ H.IsLoopless ∧
      (∀ p, H.t (Sum.inl p) = 1) ∧ (∀ e, H.t (Sum.inr e) = t e) ∧
      (∀ e, (H.fst (Sum.inr e)).1 = e.1.out.1 ∧ (H.snd (Sum.inr e)).1 = e.1.out.2) ∧
      Fintype.card (V × Fin Δ) = Fintype.card V * Δ := by
  obtain ⟨P⟩ := nonempty_portAssignment G h
  exact ⟨portExpansion t P, Z_portExpansion t P, degree_portExpansion_le t P,
    portExpansion_isLoopless t P, fun _ => rfl, fun _ => rfl, fun _ => ⟨rfl, rfl⟩,
    card_ports_expand Δ⟩

end SimpleGraph

end CriticalCounting.Ising
