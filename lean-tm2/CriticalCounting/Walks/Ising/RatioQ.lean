import CriticalCounting.Walks.Ising.RatioFront

/-!
# Walks/Ising/RatioQ: the port network over `ℚ` (computable) and its cast

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §2,
paragraph "The walk" (`paper/critical-counting-walks.tex`, lines ~93–97):

> A dart is an oriented edge. Give internal edges weight `w = 1` and external edges weight
> `w = 1/d`. Write `r_a = t_a / w_a`. For an external dart put `h_a = 1`. For an internal dart let
> `h_a` be the number of ports remaining in its direction, including its head, divided by `d`.
> On nonreversing turns use `Q_ab = w_b h_b / h_a` (2.1). Kill with the remaining probability.

and the first sentences of §2 (lines ~88–90): "Insert one edge `e = uv` at a time, starting with
the empty edge set. ... Put `e` at an end port `x` of `u`."

The algorithm runs on rational data.  This file defines, without any noncomputable ingredient,
the turn network of the port expansion over `ℚ` from a multigraph with rational edge parameters,
and proves that its cast to `ℝ` is `portNet` of `RatioNet.lean`, so every real-valued statement
about `portNet` (validity, Lemma 2.1, insertion, telescoping) applies to it.

## Definitions (all computable)

* `QMultigraph V E`: endpoints `fst snd : E → V` and rational parameters `t : E → ℚ`;
  `toReal` is the real `WeightedMultigraph` (only used in statements); `prefixQ G k` keeps the
  parameters of the edges `< k` (`E = Fin m`).
* `xTail`, `xHead`: tails and heads of the darts of the expansion (equal to `dartTail`,
  `dartHead` of `expand`, by `xTail_eq`, `xHead_eq`).
* `wQ`, `hQ`: `w` and `h` over `ℚ`; `hQ = hNum / d` on internal darts and `1` on external darts.
* `portNetQ G pf ps : TurnNet (V × Fin Δ) (XDart V E Δ) ℚ`, with
  `Q a b = [tail b = head a ∧ b ≠ rev a] · wQ b · hQ b / hQ a` and `r f = t_f / wQ f`.
* For `E = Fin m`, the network of insertion `k`, `insNetQ G pf ps k = portNetQ (prefixQ G (k+1))`
  with the front-swapped ports of `RatioFront.lean`, and the points `insPort`, `insArr`,
  `insDep` (`x = (fst k, 0)`, `c₀ = (inr k, false)`, `b₀ = (inl (fst k, 0), true)`).

With `V = Fin n` and `E = Fin m`, the vertex type `Fin n × Fin Δ` and the dart type
`XDart (Fin n) (Fin m) Δ = ((Fin n × Fin (Δ - 1)) ⊕ Fin m) × Bool` are `Fintype`s with computable
`DecidableEq`.

## Main results

* **`portNetQ_map`**: `(portNetQ G pf ps).map (↑) = portNet G.toReal pf ps`.
* `portNetQ_valid`: the cast network satisfies `TurnNet.Valid (Δ − 1)` for `3 ≤ Δ`, distinct
  ports for distinct edge-ends and `|t_e| ≤ 1/(Δ − 1)` (stated over `ℚ`).
* `insNetQ_ratio`, `insNetQ_valid`, `insNetQ_ratio_mul`, **`Z_eq_prod_insNetQ`**:
  `Z_I(G) = ∏_{k < m} ratio_k` with `ratio_k` the ratio (2.5) of the cast of `insNetQ G pf ps k`.

## Deviations

* `hQ` of an external dart is `1` literally, as in `Proposal.h`; on internal darts it is
  `hNum / d` (no hypothesis on `Δ` is needed for the cast identity).
* `Q` is written with the explicit nonreversing-continuation test `tail b = head a ∧ b ≠ rev a`
  (decided by `DecidableEq`), which is the condition `Step` of `Proposal.proposal` with the full
  residual.
-/

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Ising

open CriticalCounting.Ising CriticalCounting.Ising.Proposal WeightedMultigraph

/-- A multigraph with rational edge parameters: the input of the algorithm. -/
structure QMultigraph (V E : Type*) where
  /-- First endpoint. -/
  fst : E → V
  /-- Second endpoint. -/
  snd : E → V
  /-- Rational edge parameter `t_e`. -/
  t : E → ℚ

namespace QMultigraph

variable {V E : Type*}

/-- The real weighted multigraph of a rational one. -/
noncomputable def toReal (G : QMultigraph V E) : WeightedMultigraph V E where
  fst := G.fst
  snd := G.snd
  t e := (G.t e : ℝ)

@[simp] lemma toReal_fst (G : QMultigraph V E) : G.toReal.fst = G.fst := rfl
@[simp] lemma toReal_snd (G : QMultigraph V E) : G.toReal.snd = G.snd := rfl
@[simp] lemma toReal_t (G : QMultigraph V E) (e : E) : G.toReal.t e = (G.t e : ℝ) := rfl

/-- The graph after inserting the edges `0, …, k − 1` (later parameters set to `0`). -/
def prefixQ {m : ℕ} (G : QMultigraph V (Fin m)) (k : ℕ) : QMultigraph V (Fin m) where
  fst := G.fst
  snd := G.snd
  t e := if (e : ℕ) < k then G.t e else 0

lemma toReal_prefixQ {m : ℕ} (G : QMultigraph V (Fin m)) (k : ℕ) :
    (G.prefixQ k).toReal = prefixGraph G.toReal k := by
  simp only [toReal, prefixQ, prefixGraph, WeightedMultigraph.mk.injEq, true_and]
  funext e
  split_ifs <;> simp

end QMultigraph

variable {V E : Type*} {Δ : ℕ}

/-- The tail of a dart of the expansion (computable form of `dartTail (expand …)`). -/
def xTail (fst snd : E → V) (pf ps : E → Fin Δ) : XDart V E Δ → V × Fin Δ
  | (Sum.inl p, true) => portLo p
  | (Sum.inl p, false) => portHi p
  | (Sum.inr e, true) => (fst e, pf e)
  | (Sum.inr e, false) => (snd e, ps e)

/-- The head of a dart of the expansion (computable form of `dartHead (expand …)`). -/
def xHead (fst snd : E → V) (pf ps : E → Fin Δ) : XDart V E Δ → V × Fin Δ
  | (Sum.inl p, true) => portHi p
  | (Sum.inl p, false) => portLo p
  | (Sum.inr e, true) => (snd e, ps e)
  | (Sum.inr e, false) => (fst e, pf e)

/-- The weight `w` over `ℚ`: `1` on internal darts, `1/d` on external darts. -/
def wQ : XDart V E Δ → ℚ
  | (Sum.inl _, _) => 1
  | (Sum.inr _, _) => 1 / ((Δ - 1 : ℕ) : ℚ)

/-- The function `h` over `ℚ`: `hNum / d` on internal darts, `1` on external darts. -/
def hQ : XDart V E Δ → ℚ
  | (Sum.inl p, b) => (hNum (E := E) (Sum.inl p, b) : ℚ) / ((Δ - 1 : ℕ) : ℚ)
  | (Sum.inr _, _) => 1

/-- The parameters of the expansion over `ℚ`: `1` on internal edges, `t_e` on external edges. -/
def tQ (G : QMultigraph V E) : (V × Fin (Δ - 1)) ⊕ E → ℚ := Sum.elim (fun _ => 1) G.t

/-- **The port network over `ℚ`.** -/
def portNetQ [DecidableEq V] [DecidableEq E] (G : QMultigraph V E) (pf ps : E → Fin Δ) :
    TurnNet (V × Fin Δ) (XDart V E Δ) ℚ where
  head := xHead G.fst G.snd pf ps
  tail := xTail G.fst G.snd pf ps
  Q a b := if xTail G.fst G.snd pf ps b = xHead G.fst G.snd pf ps a ∧ b ≠ rev a then
    wQ b * hQ b / hQ a else 0
  r f := tQ G f.1 / wQ f

/-! ### Casts -/

lemma xTail_eq (H : WeightedMultigraph V E) (pf ps : E → Fin Δ) :
    xTail H.fst H.snd pf ps = dartTail (H.expand Δ pf ps) := by
  funext f
  obtain ⟨p | e, _ | _⟩ := f <;> rfl

lemma xHead_eq (H : WeightedMultigraph V E) (pf ps : E → Fin Δ) :
    xHead H.fst H.snd pf ps = dartHead (H.expand Δ pf ps) := by
  funext f
  obtain ⟨p | e, _ | _⟩ := f <;> rfl

lemma cast_wQ (f : XDart V E Δ) : ((wQ f : ℚ) : ℝ) = w f := by
  obtain ⟨p | e, b⟩ := f
  · simp [wQ, w]
  · simp [wQ, w, dR]

lemma cast_hQ (f : XDart V E Δ) : ((hQ f : ℚ) : ℝ) = h f := by
  obtain ⟨p | e, b⟩ := f
  · have hΔ : 2 ≤ Δ := by have := p.2.isLt; omega
    rw [h_eq hΔ]
    simp only [hQ, Rat.cast_div, Rat.cast_natCast, dR]
  · simp [hQ, h]

lemma cast_tQ (G : QMultigraph V E) (s : (V × Fin (Δ - 1)) ⊕ E) :
    ((tQ (Δ := Δ) G s : ℚ) : ℝ) = Sum.elim (fun _ => (1 : ℝ)) G.toReal.t s := by
  rcases s with p | e
  · simp [tQ]
  · simp [tQ, QMultigraph.toReal]

variable [DecidableEq V] [DecidableEq E]

/-- **The rational port network casts to the real one.** -/
theorem portNetQ_map [Fintype V] (G : QMultigraph V E) (pf ps : E → Fin Δ) :
    (portNetQ G pf ps).map (fun q : ℚ => (q : ℝ)) = portNet G.toReal pf ps := by
  have hh := xHead_eq G.toReal pf ps
  have htl := xTail_eq G.toReal pf ps
  simp only [TurnNet.map, portNetQ, portNet, TurnNet.mk.injEq]
  refine ⟨hh, htl, funext fun a => funext fun b => ?_, funext fun f => ?_⟩
  · have hp := portNet_Q_eq G.toReal pf ps a b
    rw [portNet_Q] at hp
    rw [hp]
    change ((if xTail G.toReal.fst G.toReal.snd pf ps b = xHead G.toReal.fst G.toReal.snd pf ps a ∧
      b ≠ rev a then wQ b * hQ b / hQ a else 0 : ℚ) : ℝ) = _
    rw [hh, htl]
    by_cases hc : dartTail (G.toReal.expand Δ pf ps) b = dartHead (G.toReal.expand Δ pf ps) a ∧
        b ≠ rev a
    · rw [if_pos hc, if_pos hc, Rat.cast_div, Rat.cast_mul, cast_wQ, cast_hQ, cast_hQ]
    · rw [if_neg hc, if_neg hc, Rat.cast_zero]
  · rw [Rat.cast_div, cast_wQ, cast_tQ]
    obtain ⟨p | e, b⟩ := f <;> rfl

/-- The rational edge bound `|t_e| ≤ 1/(Δ−1)` gives the real one. -/
lemma toReal_t_abs (G : QMultigraph V E) (ht : ∀ e, |G.t e| ≤ 1 / ((Δ - 1 : ℕ) : ℚ)) (e : E) :
    |G.toReal.t e| ≤ 1 / dR Δ := by
  change |(G.t e : ℝ)| ≤ 1 / ((Δ - 1 : ℕ) : ℝ)
  have h : ((|G.t e| : ℚ) : ℝ) ≤ ((1 / ((Δ - 1 : ℕ) : ℚ) : ℚ) : ℝ) := by exact_mod_cast ht e
  rw [Rat.cast_abs, Rat.cast_div, Rat.cast_one, Rat.cast_natCast] at h
  exact h

/-- **Validity of the rational port network** (after the cast). -/
theorem portNetQ_valid [Fintype V] [Fintype E] (G : QMultigraph V E) (pf ps : E → Fin Δ)
    (hΔ : 3 ≤ Δ) (hinj : Function.Injective (G.toReal.endPort pf ps))
    (ht : ∀ e, |G.t e| ≤ 1 / ((Δ - 1 : ℕ) : ℚ)) :
    ((portNetQ G pf ps).map (fun q : ℚ => (q : ℝ))).Valid (Δ - 1) := by
  rw [portNetQ_map]
  exact portNet_valid G.toReal pf ps hΔ hinj (toReal_t_abs G ht)

/-! ### The networks of the successive insertions (`E = Fin m`) -/

section Insertion

variable {m : ℕ}

/-- The rational network of insertion `k`: the graph after `k + 1` insertions, with edge `k`
moved to port `0` of its first endpoint. -/
def insNetQ (G : QMultigraph V (Fin m)) (pf ps : Fin m → Fin Δ) (k : Fin m) :
    TurnNet (V × Fin Δ) (XDart V (Fin m) Δ) ℚ :=
  portNetQ (G.prefixQ (k + 1)) (frontPf G.fst pf k) (frontPs G.fst G.snd pf ps k)

/-- The port `x = (fst k, 0)` of insertion `k`. -/
def insPort (G : QMultigraph V (Fin m)) (hΔ : 2 ≤ Δ) (k : Fin m) : V × Fin Δ :=
  (G.fst k, ⟨0, by omega⟩)

/-- The arrival `c₀ = (inr k, false)` (the new external edge, into `x`). -/
def insArr (k : Fin m) : XDart V (Fin m) Δ := (Sum.inr k, false)

/-- The departure `b₀ = (inl (fst k, 0), true)` (the internal edge out of `x`). -/
def insDep (G : QMultigraph V (Fin m)) (hΔ : 2 ≤ Δ) (k : Fin m) : XDart V (Fin m) Δ :=
  (Sum.inl (G.fst k, ⟨0, by omega⟩), true)

lemma insNetQ_map [Fintype V] (G : QMultigraph V (Fin m)) (pf ps : Fin m → Fin Δ) (k : Fin m) :
    (insNetQ G pf ps k).map (fun q : ℚ => (q : ℝ)) =
      portNet (prefixGraph G.toReal (k + 1)) (frontPf G.toReal.fst pf k)
        (frontPs G.toReal.fst G.toReal.snd pf ps k) := by
  rw [insNetQ, portNetQ_map, QMultigraph.toReal_prefixQ]
  rfl

/-- The ratio of the cast insertion network is `insRatio` of `RatioFront.lean`. -/
theorem insNetQ_ratio [Fintype V] (G : QMultigraph V (Fin m)) (pf ps : Fin m → Fin Δ)
    (hΔ : 2 ≤ Δ) (k : Fin m) :
    ((insNetQ G pf ps k).map (fun q : ℚ => (q : ℝ))).ratio (insPort G hΔ k) (insArr k)
      (insDep G hΔ k) = insRatio G.toReal pf ps hΔ k := by
  rw [insNetQ_map]
  rfl

variable [Fintype V] (G : QMultigraph V (Fin m)) (pf ps : Fin m → Fin Δ)
  (hΔ : 3 ≤ Δ) (hinj : Function.Injective (G.toReal.endPort pf ps))
  (ht : ∀ e, |G.t e| ≤ 1 / ((Δ - 1 : ℕ) : ℚ))

include hΔ hinj ht

/-- Every insertion network is valid (after the cast). -/
theorem insNetQ_valid (k : Fin m) :
    ((insNetQ G pf ps k).map (fun q : ℚ => (q : ℝ))).Valid (Δ - 1) := by
  rw [insNetQ_map]
  exact portNet_valid (prefixGraph G.toReal (k + 1)) _ _ hΔ
    (front_injective (prefixGraph G.toReal (k + 1)) pf ps hinj k)
    (prefixGraph_t_abs G.toReal (toReal_t_abs G ht) (by omega) (k + 1))

/-- **One insertion, rational form.** `ratio_k · Z_I(after k) = Z_I(after k + 1)`, and
`Z_I(after k) > 0`. -/
theorem insNetQ_ratio_mul (k : Fin m) :
    ((insNetQ G pf ps k).map (fun q : ℚ => (q : ℝ))).ratio (insPort G (by omega) k) (insArr k)
        (insDep G (by omega) k) * (G.prefixQ k).toReal.Z = (G.prefixQ (k + 1)).toReal.Z ∧
      0 < (G.prefixQ k).toReal.Z := by
  rw [insNetQ_ratio, QMultigraph.toReal_prefixQ, QMultigraph.toReal_prefixQ]
  exact insRatio_mul G.toReal pf ps hΔ hinj (toReal_t_abs G ht) k

/-- **Telescoping, rational form.** `Z_I(G) = ∏_{k < m} ratio_k`, with `ratio_k` the insertion
ratio (2.5) of the cast of the rational network `insNetQ G pf ps k`. -/
theorem Z_eq_prod_insNetQ :
    G.toReal.Z = ∏ k : Fin m, ((insNetQ G pf ps k).map (fun q : ℚ => (q : ℝ))).ratio
      (insPort G (by omega) k) (insArr k) (insDep G (by omega) k) := by
  rw [Z_eq_prod_insRatio G.toReal pf ps hΔ hinj (toReal_t_abs G ht)]
  refine prod_congr rfl fun k _ => ?_
  rw [insNetQ_ratio]

/-- Every insertion ratio is positive. -/
theorem insNetQ_ratio_pos (k : Fin m) :
    0 < ((insNetQ G pf ps k).map (fun q : ℚ => (q : ℝ))).ratio (insPort G (by omega) k)
      (insArr k) (insDep G (by omega) k) := by
  rw [insNetQ_ratio]
  exact insRatio_pos G.toReal pf ps hΔ hinj (toReal_t_abs G ht) k

end Insertion

end CriticalCounting.Walks.Ising
