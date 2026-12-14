import CriticalCounting.Walks.Ising.RatioInsert

/-!
# Walks/Ising/RatioFront: inserting the edges one at a time (port choice and telescoping)

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §2
(`paper/critical-counting-walks.tex`, lines ~88–90):

> Insert one edge `e = uv` at a time, starting with the empty edge set. The ratio for the new
> edge is `1 + t_e E_before[σ_u σ_v] ∈ [1−1/d, 1+1/d]`. To isolate it, replace each vertex by a
> path of `Δ` ports, attaching its incident edges to distinct ports. Put `e` at an end port `x`
> of `u`. ... Removing `e` leaves `x` a leaf whose spin integrates out, so the ratio equals
> `Z_H/Z_{H−x}`.

`RatioInsert.lean` proves the insertion identity when the new edge already sits at port `0` of its
first endpoint.  This file supplies the two remaining pieces used by the algorithm:

* **Port choice.** From any port maps `pf ps` with distinct ports for distinct edge-ends, the
  front-swapped maps `frontPf fst pf e₀`, `frontPs fst snd pf ps e₀` exchange, at the vertex
  `u = fst e₀` only, the port `pf e₀` with port `0`.  They again use distinct ports
  (`front_injective`) and put `e₀` at port `0` of `u` (`frontPf_self`).  Both maps are computable
  (they only compare vertices and apply `Equiv.swap` on `Fin Δ`).
* **Telescoping.** For edges indexed by `Fin m` (inserted in the order `0, 1, …, m−1`),
  `prefixGraph H k` keeps the parameters of the edges `< k` and sets the others to `0` (the graph
  after `k` insertions).  `insRatio H pf ps hΔ k` is the ratio (2.5) of the port network of
  `prefixGraph H (k+1)` with the front-swapped ports of edge `k`, `x = (fst k, 0)`, the external
  arrival `c₀ = (inr k, false)` and the internal departure `b₀ = (inl (fst k, 0), true)`.

## Main results

* `portNet_ratio_insert_front`: `ratio · Z_I(H with t_{e₀} = 0) = Z_I(H)` with the front-swapped
  ports, for **any** injective port maps `pf ps` and **any** edge `e₀`.
* `insRatio_mul`: `insRatio k · Z_I(prefix k) = Z_I(prefix (k+1))`; `Z_prefixGraph_pos`,
  `insRatio_pos`.
* **`Z_eq_prod_insRatio`**: `Z_I(H) = ∏_{k < m} insRatio k` (`Z_I` of the empty edge set is `1`,
  `Z_prefixGraph_zero`).
* `portExpansion_ratio_insert_front`: the insertion identity for a simple graph with a port
  assignment, with the front-swapped maps of `portFst P`, `portSnd P`.

## Deviations

* "Starting with the empty edge set" is modelled by keeping every edge and setting the parameters
  of the edges not yet inserted to `0` (their factors are then `1`); the port expansion therefore
  keeps all external edges, the ones not yet inserted with `t = 0`.  The exact identities do not
  depend on this choice.
* The paper puts `e` at "an end port of `u`"; here always port `0` of the first endpoint
  `u = fst e`.  The port maps are changed only at `u` and only by one transposition.
* `Z_eq_prod_insRatio` is stated for `E = Fin m`, edges inserted in increasing order.
-/

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Ising

open CriticalCounting.Ising CriticalCounting.Ising.Proposal WeightedMultigraph

section Front

variable {V E : Type*} [DecidableEq V] {Δ : ℕ}

/-- The transposition of port `i` with port `0` at the vertex `u` (identity at other vertices). -/
def frontSwap (u : V) (i : Fin Δ) (p : V × Fin Δ) : V × Fin Δ :=
  if p.1 = u then (p.1, Equiv.swap i ⟨0, i.pos⟩ p.2) else p

lemma frontSwap_fst (u : V) (i : Fin Δ) (p : V × Fin Δ) : (frontSwap u i p).1 = p.1 := by
  unfold frontSwap
  split_ifs <;> rfl

lemma frontSwap_involutive (u : V) (i : Fin Δ) : Function.Involutive (frontSwap u i) := by
  intro p
  have h1 := frontSwap_fst u i p
  unfold frontSwap at h1 ⊢
  by_cases hp : p.1 = u
  · rw [if_pos hp] at h1 ⊢
    rw [if_pos (by rw [h1]; exact hp)]
    simp
  · rw [if_neg hp] at h1 ⊢
    rw [if_neg hp]

lemma frontSwap_injective (u : V) (i : Fin Δ) : Function.Injective (frontSwap u i) :=
  (frontSwap_involutive u i).injective

lemma frontSwap_self (u : V) (i : Fin Δ) : frontSwap u i (u, i) = (u, ⟨0, i.pos⟩) := by
  simp [frontSwap]

/-- The front-swapped port of the first end of `e`: port `pf e₀` and port `0` exchanged at
`fst e₀`. -/
def frontPf (fst : E → V) (pf : E → Fin Δ) (e₀ e : E) : Fin Δ :=
  (frontSwap (fst e₀) (pf e₀) (fst e, pf e)).2

/-- The front-swapped port of the second end of `e`. -/
def frontPs (fst snd : E → V) (pf ps : E → Fin Δ) (e₀ e : E) : Fin Δ :=
  (frontSwap (fst e₀) (pf e₀) (snd e, ps e)).2

/-- The new edge sits at port `0` of its first endpoint. -/
lemma frontPf_self (fst : E → V) (pf : E → Fin Δ) (e₀ : E) :
    frontPf fst pf e₀ e₀ = ⟨0, (pf e₀).pos⟩ := by
  rw [frontPf, frontSwap_self]

lemma frontPf_self_val (fst : E → V) (pf : E → Fin Δ) (e₀ : E) :
    (frontPf fst pf e₀ e₀ : ℕ) = 0 := by
  rw [frontPf_self]

/-- The front-swapped end ports are the old ones moved by `frontSwap`. -/
lemma endPort_front (H : WeightedMultigraph V E) (pf ps : E → Fin Δ) (e₀ : E) (s : E ⊕ E) :
    H.endPort (frontPf H.fst pf e₀) (frontPs H.fst H.snd pf ps e₀) s =
      frontSwap (H.fst e₀) (pf e₀) (H.endPort pf ps s) := by
  rcases s with e | e
  · exact Prod.ext (frontSwap_fst (H.fst e₀) (pf e₀) (H.fst e, pf e)).symm rfl
  · exact Prod.ext (frontSwap_fst (H.fst e₀) (pf e₀) (H.snd e, ps e)).symm rfl

/-- **The front-swapped ports are distinct for distinct edge-ends.** -/
theorem front_injective (H : WeightedMultigraph V E) (pf ps : E → Fin Δ)
    (hinj : Function.Injective (H.endPort pf ps)) (e₀ : E) :
    Function.Injective (H.endPort (frontPf H.fst pf e₀) (frontPs H.fst H.snd pf ps e₀)) := by
  intro s s' h
  rw [endPort_front, endPort_front] at h
  exact hinj (frontSwap_injective _ _ h)

end Front

section Insert

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Δ : ℕ}
variable (H : WeightedMultigraph V E) (pf ps : E → Fin Δ)

/-- **Lemma 2.1, insertion form, for arbitrary port maps.** Given any port maps with distinct
ports for distinct edge-ends and any edge `e₀`, move `e₀` to port `0` of `u = fst e₀`
(`frontPf`, `frontPs`).  With `x = (u, 0)`, the external arrival `c₀ = (inr e₀, false)` and the
internal departure `b₀ = (inl (u, 0), true)`:
`ratio x c₀ b₀ · Z_I(H with t_{e₀} = 0) = Z_I(H)`, and `Z_I(H with t_{e₀} = 0) > 0`. -/
theorem portNet_ratio_insert_front (hΔ : 3 ≤ Δ) (hinj : Function.Injective (H.endPort pf ps))
    (ht : ∀ e, |H.t e| ≤ 1 / dR Δ) (e₀ : E) :
    (portNet H (frontPf H.fst pf e₀) (frontPs H.fst H.snd pf ps e₀)).ratio
        (H.fst e₀, ⟨0, by omega⟩) (Sum.inr e₀, false)
        (Sum.inl (H.fst e₀, ⟨0, by omega⟩), true) * (withoutEdge H e₀).Z = H.Z ∧
      0 < (withoutEdge H e₀).Z := by
  have h := portNet_ratio_insert H (frontPf H.fst pf e₀) (frontPs H.fst H.snd pf ps e₀) hΔ
    (front_injective H pf ps hinj e₀) ht e₀ (frontPf_self_val H.fst pf e₀)
  rw [frontPf_self] at h
  exact h

end Insert

/-! ### Inserting the edges `0, 1, …, m − 1` in order -/

section Prefix

variable {V : Type*} [Fintype V] [DecidableEq V] {m Δ : ℕ}

/-- The graph after inserting the edges `0, …, k − 1`: parameters of later edges set to `0`. -/
noncomputable def prefixGraph (H : WeightedMultigraph V (Fin m)) (k : ℕ) :
    WeightedMultigraph V (Fin m) where
  fst := H.fst
  snd := H.snd
  t e := if (e : ℕ) < k then H.t e else 0

variable (H : WeightedMultigraph V (Fin m)) (pf ps : Fin m → Fin Δ)

@[simp] lemma prefixGraph_fst (k : ℕ) : (prefixGraph H k).fst = H.fst := rfl
@[simp] lemma prefixGraph_snd (k : ℕ) : (prefixGraph H k).snd = H.snd := rfl

lemma prefixGraph_endPort (k : ℕ) : (prefixGraph H k).endPort pf ps = H.endPort pf ps := rfl

/-- Removing edge `k` from the graph after `k + 1` insertions gives the graph after `k`. -/
lemma withoutEdge_prefixGraph (k : Fin m) :
    withoutEdge (prefixGraph H (k + 1)) k = prefixGraph H k := by
  simp only [withoutEdge, prefixGraph, WeightedMultigraph.mk.injEq, true_and]
  funext e
  by_cases he : e = k
  · subst he
    simp
  · rw [Function.update_of_ne he]
    have : (e : ℕ) ≠ k := fun h => he (Fin.ext h)
    by_cases hlt : (e : ℕ) < k
    · rw [if_pos (by omega), if_pos hlt]
    · rw [if_neg (by omega), if_neg hlt]

lemma prefixGraph_all : prefixGraph H m = H := by
  cases H
  simp only [prefixGraph, WeightedMultigraph.mk.injEq, true_and]
  funext e
  rw [if_pos e.isLt]

/-- With no edge inserted the normalized partition function is `1`. -/
lemma Z_prefixGraph_zero : (prefixGraph H 0).Z = 1 := by
  simp only [Z, edgeFactor, prefixGraph, Nat.not_lt_zero, if_false, zero_mul, add_zero,
    prod_const_one, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul,
    mul_one, Nat.cast_pow, Nat.cast_ofNat]
  exact inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero)

lemma prefixGraph_t_abs {Δ : ℕ} (ht : ∀ e, |H.t e| ≤ 1 / dR Δ) (hΔ : 2 ≤ Δ) (k : ℕ) (e : Fin m) :
    |(prefixGraph H k).t e| ≤ 1 / dR Δ := by
  change |(if (e : ℕ) < k then H.t e else 0)| ≤ 1 / dR Δ
  split_ifs
  · exact ht e
  · rw [abs_zero]
    exact div_nonneg zero_le_one (dR_pos hΔ).le

/-- The insertion ratio of edge `k`: the ratio (2.5) on the port network of the graph after
`k + 1` insertions, with edge `k` moved to port `0` of its first endpoint. -/
noncomputable def insRatio (hΔ : 2 ≤ Δ) (k : Fin m) : ℝ :=
  (portNet (prefixGraph H (k + 1)) (frontPf H.fst pf k) (frontPs H.fst H.snd pf ps k)).ratio
    (H.fst k, ⟨0, by omega⟩) (Sum.inr k, false) (Sum.inl (H.fst k, ⟨0, by omega⟩), true)

variable (hΔ : 3 ≤ Δ) (hinj : Function.Injective (H.endPort pf ps))
  (ht : ∀ e, |H.t e| ≤ 1 / dR Δ)

include hΔ hinj ht

/-- **One insertion.** `insRatio k · Z_I(after k) = Z_I(after k + 1)`, and `Z_I(after k) > 0`. -/
theorem insRatio_mul (k : Fin m) :
    insRatio H pf ps (by omega) k * (prefixGraph H k).Z = (prefixGraph H (k + 1)).Z ∧
      0 < (prefixGraph H k).Z := by
  have h := portNet_ratio_insert_front (prefixGraph H (k + 1)) pf ps hΔ hinj
    (prefixGraph_t_abs H ht (by omega) (k + 1)) k
  rw [withoutEdge_prefixGraph] at h
  exact h

theorem Z_prefixGraph_pos (k : ℕ) : 0 < (prefixGraph H k).Z := by
  rw [← Z_expand (prefixGraph H k) Δ pf ps, Z_eq_ZEven_univ]
  exact ZEven_pos (prefixGraph H k) pf ps hΔ (prefixGraph_t_abs H ht (by omega) k) univ

theorem insRatio_pos (k : Fin m) : 0 < insRatio H pf ps (by omega) k := by
  obtain ⟨h1, h2⟩ := insRatio_mul H pf ps hΔ hinj ht k
  have h3 := Z_prefixGraph_pos H pf ps hΔ hinj ht (k + 1)
  rw [← h1] at h3
  exact pos_of_mul_pos_left h3 h2.le

/-- **Telescoping (§2, "Insert one edge at a time").** -/
theorem Z_eq_prod_insRatio : H.Z = ∏ k : Fin m, insRatio H pf ps (by omega) k := by
  set f : ℕ → ℝ := fun k => if hk : k < m then insRatio H pf ps (by omega) ⟨k, hk⟩ else 1 with hf
  have key : ∀ j, j ≤ m → (prefixGraph H j).Z = ∏ k ∈ range j, f k := by
    intro j
    induction j with
    | zero => intro _; rw [Z_prefixGraph_zero, prod_range_zero]
    | succ j ih =>
      intro hj
      rw [prod_range_succ, ← ih (by omega)]
      have h := (insRatio_mul H pf ps hΔ hinj ht ⟨j, by omega⟩).1
      have hfj : f j = insRatio H pf ps (by omega) ⟨j, by omega⟩ := by
        rw [hf]
        exact dif_pos (by omega)
      rw [hfj]
      exact h.symm.trans (mul_comm _ _)
  have hm : H.Z = (prefixGraph H m).Z := by rw [prefixGraph_all]
  rw [hm, key m le_rfl, ← Fin.prod_univ_eq_prod_range]
  refine prod_congr rfl fun k _ => ?_
  rw [hf]
  exact dif_pos k.isLt

end Prefix

/-! ### Simple graphs with a port assignment -/

section SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ}

/-- **Lemma 2.1, insertion form, for a simple graph with any port assignment.** The edge `e₀` is
moved to port `0` of `u = e₀.out.1` by `frontPf`/`frontPs` applied to `portFst P`, `portSnd P`. -/
theorem portExpansion_ratio_insert_front (t : Sym2 V → ℝ) (P : PortAssignment G Δ) (hΔ : 3 ≤ Δ)
    (ht : ∀ e : G.edgeSet, |t e.1| ≤ 1 / dR Δ) (e₀ : G.edgeSet) :
    (portNet (ofSimpleGraph G t) (frontPf (ofSimpleGraph G t).fst (portFst P) e₀)
        (frontPs (ofSimpleGraph G t).fst (ofSimpleGraph G t).snd (portFst P) (portSnd P) e₀)).ratio
        (e₀.1.out.1, ⟨0, by omega⟩) (Sum.inr e₀, false)
        (Sum.inl (e₀.1.out.1, ⟨0, by omega⟩), true) *
        ZSimple G (Function.update t e₀.1 0) = ZSimple G t ∧
      0 < ZSimple G (Function.update t e₀.1 0) := by
  have h := portNet_ratio_insert_front (ofSimpleGraph G t) (portFst P) (portSnd P) hΔ
    (endPort_injective t P) ht e₀
  rw [withoutEdge_ofSimpleGraph, Z_ofSimpleGraph, Z_ofSimpleGraph] at h
  exact h

end SimpleGraph

end CriticalCounting.Walks.Ising
