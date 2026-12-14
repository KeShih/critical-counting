import CriticalCounting.Walks.Ising.RatioLemma

/-!
# Walks/Ising/RatioInsert: Lemma 2.1 in insertion form

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §2
(`paper/critical-counting-walks.tex`, lines ~88–90):

> Insert one edge `e = uv` at a time, starting with the empty edge set. The ratio for the new
> edge is `1 + t_e E_before[σ_u σ_v] ∈ [1−1/d, 1+1/d]`. To isolate it, replace each vertex by a
> path of `Δ` ports, attaching its incident edges to distinct ports. Put `e` at an end port `x`
> of `u`. Internal edges have parameter one. ... The expanded graph `H` has degree at most three.
> Removing `e` leaves `x` a leaf whose spin integrates out, so the ratio equals `Z_H/Z_{H−x}`.

and Lemma 2.1 (the ratio is `1 + Q_{c₀b₀} [F_{b₀}({x})]_{c₀}`).

## Convention

The edge `e₀` being inserted is attached at port `0` of its **first** endpoint: `pf e₀ = 0`, so
`x = (H.fst e₀, pf e₀)` is an end port of the port path of `H.fst e₀`.  Its two edges in the
expansion are the external edge `inr e₀` and the internal edge `inl (H.fst e₀, 0)`.  The arrival
is the external dart `c₀ = (inr e₀, false)` (from `(H.snd e₀, ps e₀)` into `x`) and the departure
is the internal dart `b₀ = (inl (H.fst e₀, 0), true)` (from `x` to the next port).  The graph
before the insertion is `withoutEdge H e₀`, i.e. `H` with `t_{e₀} = 0` (the factor of `e₀` is
then `1`).  Since `Z_expand` holds for all port maps, every insertion of the algorithm can use its
own port maps with the new edge at port `0`.

## Main results

* `degree_firstPort_le`: the port `x` has degree at most two in the expansion.
* `ZEven_withoutEdge`: `Z_I(H with t_{e₀} = 0) = Z_{X − x}` (the leaf `x` integrates out).
* **`portNet_ratio_insert`**: `ratio x c₀ b₀ · Z_I(H with t_{e₀} = 0) = Z_I(H)`, and
  `Z_I(H with t_{e₀} = 0) > 0`.
* `portExpansion_ratio_insert`: the same for a simple graph `G` with a port assignment `P`
  (`portExpansion`), with `Z_I(G)` written `ZSimple G t` and the graph before insertion
  `ZSimple G (update t e₀ 0)`.

## Deviations

* "Before inserting `e`" is modelled by setting `t_{e₀} = 0` rather than deleting `e₀` from the
  edge type; the partition functions agree (the factor of `e₀` is `1`).
* The paper allows either end port; only port `0` of the first endpoint is formalized.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Ising

open CriticalCounting.Ising CriticalCounting.Ising.Proposal WeightedMultigraph

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Δ : ℕ}

/-- `H` with the parameter of `e₀` set to `0`: the graph before inserting `e₀`. -/
def withoutEdge (H : WeightedMultigraph V E) (e₀ : E) : WeightedMultigraph V E where
  fst := H.fst
  snd := H.snd
  t := Function.update H.t e₀ 0

variable (H : WeightedMultigraph V E) (pf ps : E → Fin Δ)

local notation "X" => H.expand Δ pf ps

/-- The end port `x = (fst e₀, pf e₀)` with `pf e₀ = 0` has degree at most two. -/
theorem degree_firstPort_le (hinj : Function.Injective (H.endPort pf ps)) (e₀ : E)
    (hpf : (pf e₀ : ℕ) = 0) : (X).degree (H.fst e₀, pf e₀) ≤ 2 := by
  set x : V × Fin Δ := (H.fst e₀, pf e₀)
  rw [degree_eq_sum, Fintype.sum_sum_type]
  have hint : ∑ p : V × Fin (Δ - 1),
      ((if portLo p = x then 1 else 0) + (if portHi p = x then 1 else 0)) ≤ 1 := by
    rw [sum_add_distrib]
    have h2 : ∑ p : V × Fin (Δ - 1), (if portHi p = x then 1 else 0) = 0 := by
      refine sum_eq_zero fun p _ => if_neg ?_
      intro h
      have := congrArg (fun y => (y.2 : ℕ)) h
      simp only [portHi, x, hpf] at this
      omega
    rw [h2, add_zero]
    exact sum_ite_eq_le_one portLo_injective x
  have hext : ∑ e, ((if (H.fst e, pf e) = x then 1 else 0) +
      (if (H.snd e, ps e) = x then 1 else 0)) ≤ 1 := by
    have := sum_ite_eq_le_one hinj x
    rw [Fintype.sum_sum_type, ← sum_add_distrib] at this
    exact this
  exact (add_le_add hint hext).trans (by norm_num)

/-- **The leaf integrates out.** If `e₀` is attached at a port `x` of degree at most two, the
partition function of the expansion with `t_{e₀} = 0` is `Z_{X − x}`. -/
theorem ZEven_withoutEdge (hinj : Function.Injective (H.endPort pf ps)) (e₀ : E)
    (hx : (X).degree (H.fst e₀, pf e₀) ≤ 2) :
    ((withoutEdge H e₀).expand Δ pf ps).ZEven univ = (X).ZEven (univ.erase (H.fst e₀, pf e₀)) := by
  set x : V × Fin Δ := (H.fst e₀, pf e₀) with hxdef
  set X' := (withoutEdge H e₀).expand Δ pf ps with hX'
  have hinj' : Function.Injective ((withoutEdge H e₀).endPort pf ps) := hinj
  have hl' : X'.IsLoopless := expand_loopless (withoutEdge H e₀) pf ps hinj'
  have ht0 : X'.t (Sum.inr e₀) = 0 := Function.update_self e₀ 0 H.t
  have htne : ∀ e, e ≠ Sum.inr e₀ → X'.t e = (X).t e := by
    rintro (p | e) he
    · rfl
    · exact Function.update_of_ne (fun h => he (by rw [h])) 0 H.t
  rw [X'.ZEven_eq_add_sum x univ]
  have hpoly : ∑ C ∈ X'.polymersThrough x univ, (∏ e ∈ C, X'.t e) * X'.ZEven (univ \ X'.support C)
      = 0 := by
    refine sum_eq_zero fun C hC => ?_
    obtain ⟨-, hCe, hCx⟩ := mem_polymersThrough.1 hC
    have hmem : Sum.inr e₀ ∈ C := by
      by_contra hno
      have hd0 : X'.degIn C x ≠ 0 := mem_support_iff_degIn_ne_zero.1 hCx.1
      have hcard : X'.degIn C x ≤ 1 := by
        rw [← card_filter_inc_eq_degIn X' hl' C x]
        have hsub : C.filter (X'.Inc x) ⊆ (univ.filter (X'.Inc x)).erase (Sum.inr e₀) := by
          intro e he
          rw [mem_filter] at he
          exact mem_erase.2 ⟨fun h => hno (h ▸ he.1), mem_filter.2 ⟨mem_univ _, he.2⟩⟩
        refine (card_le_card hsub).trans ?_
        have hin : Sum.inr e₀ ∈ univ.filter (X'.Inc x) := mem_filter.2 ⟨mem_univ _, Or.inl rfl⟩
        rw [card_erase_of_mem hin, card_filter_inc_eq_degIn X' hl' univ x]
        have : X'.degIn univ x = (X).degree x := rfl
        omega
      obtain ⟨k, hk⟩ := hCe x
      omega
    rw [prod_eq_zero hmem ht0, zero_mul]
  rw [hpoly, add_zero]
  -- off `x` the two graphs agree
  unfold ZEven
  refine sum_congr rfl fun F hF => prod_congr rfl fun e he => htne e ?_
  rintro rfl
  have hFi := (mem_powerset.1 (mem_filter.1 hF).1) he
  exact (mem_erase.1 (mem_inside.1 hFi).1).1 rfl

variable (hΔ : 3 ≤ Δ) (hinj : Function.Injective (H.endPort pf ps))
  (ht : ∀ e, |H.t e| ≤ 1 / dR Δ)

include hΔ hinj ht

/-- **Lemma 2.1, insertion form.** Attach `e₀` at port `0` of its first endpoint
(`x = (fst e₀, pf e₀)`, `pf e₀ = 0`), arrive by the external dart `c₀ = (inr e₀, false)` and depart
by the internal dart `b₀ = (inl (fst e₀, 0), true)`.  Then
`ratio x c₀ b₀ · Z_I(H with t_{e₀} = 0) = Z_I(H)`, and `Z_I(H with t_{e₀} = 0) > 0`. -/
theorem portNet_ratio_insert (e₀ : E) (hpf : (pf e₀ : ℕ) = 0) :
    (portNet H pf ps).ratio (H.fst e₀, pf e₀) (Sum.inr e₀, false)
        (Sum.inl (H.fst e₀, ⟨0, by omega⟩), true) * (withoutEdge H e₀).Z = H.Z ∧
      0 < (withoutEdge H e₀).Z := by
  have hx := degree_firstPort_le H pf ps hinj e₀ hpf
  have hZ' : (withoutEdge H e₀).Z = (X).ZEven (univ.erase (H.fst e₀, pf e₀)) := by
    rw [← Z_expand (withoutEdge H e₀) Δ pf ps, Z_eq_ZEven_univ,
      ZEven_withoutEdge H pf ps hinj e₀ hx]
  have hpos := ZEven_pos H pf ps hΔ ht (univ.erase (H.fst e₀, pf e₀))
  have hb₀ : dartTail X ((Sum.inl (H.fst e₀, ⟨0, by omega⟩), true) : XDart V E Δ) =
      (H.fst e₀, pf e₀) := by
    change portLo (H.fst e₀, (⟨0, by omega⟩ : Fin (Δ - 1))) = (H.fst e₀, pf e₀)
    simp only [portLo, Prod.mk.injEq, true_and]
    exact Fin.ext hpf.symm
  rw [hZ', portNet_ratio_eq H pf ps hΔ hinj ht hx rfl hb₀ (by simp), div_mul_cancel₀ _ hpos.ne',
    ← Z_eq_ZEven_univ, Z_expand]
  exact ⟨rfl, hpos⟩

end CriticalCounting.Walks.Ising

/-! ### Simple graphs with a port assignment -/

namespace CriticalCounting.Walks.Ising

open CriticalCounting.Ising CriticalCounting.Ising.Proposal WeightedMultigraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ}

lemma withoutEdge_ofSimpleGraph (t : Sym2 V → ℝ) (e₀ : G.edgeSet) :
    withoutEdge (ofSimpleGraph G t) e₀ = ofSimpleGraph G (Function.update t e₀.1 0) := by
  simp only [withoutEdge, ofSimpleGraph, WeightedMultigraph.mk.injEq, true_and]
  funext e
  by_cases he : e = e₀
  · subst he
    simp
  · rw [Function.update_of_ne he, Function.update_of_ne (fun h => he (Subtype.ext h))]

/-- **Lemma 2.1, insertion form, for a simple graph with a port assignment.** If the edge `e₀`
uses port `0` of its first endpoint `u = e₀.out.1`, then
`ratio · Z_I(G; t with t_{e₀} = 0) = Z_I(G; t)` and the left partition function is positive. -/
theorem portExpansion_ratio_insert (t : Sym2 V → ℝ) (P : PortAssignment G Δ) (hΔ : 3 ≤ Δ)
    (ht : ∀ e : G.edgeSet, |t e.1| ≤ 1 / dR Δ) (e₀ : G.edgeSet) (hpf : (portFst P e₀ : ℕ) = 0) :
    (portNet (ofSimpleGraph G t) (portFst P) (portSnd P)).ratio (e₀.1.out.1, portFst P e₀)
        (Sum.inr e₀, false) (Sum.inl (e₀.1.out.1, ⟨0, by omega⟩), true) *
        ZSimple G (Function.update t e₀.1 0) = ZSimple G t ∧
      0 < ZSimple G (Function.update t e₀.1 0) := by
  have h := portNet_ratio_insert (ofSimpleGraph G t) (portFst P) (portSnd P) hΔ
    (endPort_injective t P) ht e₀ hpf
  rw [withoutEdge_ofSimpleGraph, Z_ofSimpleGraph, Z_ofSimpleGraph] at h
  exact h

end CriticalCounting.Walks.Ising
