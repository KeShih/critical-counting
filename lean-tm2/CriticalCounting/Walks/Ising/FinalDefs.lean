import CriticalCounting.Walks.Ising.Table
import CriticalCounting.Walks.Ising.RatioPorts

/-!
# Walks/Ising/FinalDefs: the Ising algorithm, end to end (definitions, all computable over `ℚ`)

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026),
§2 first paragraph (TeX lines ~88–90) and §2.2, last two paragraphs (TeX lines ~174–190):

> Insert one edge `e = uv` at a time, starting with the empty edge set. The ratio for the new
> edge is `1 + t_e E_before[σ_u σ_v] ∈ [1 − 1/d, 1 + 1/d]`. ...
>
> Put `m = |E(G)|`. For each insertion take
>   `ξ = (ε / (16 d² N A (m+1)))^{d+1},   M ≥ 4 d² D / ξ,   (1 − 1/d)^{2J} ≤ ξ/4`.
> Then `η ≤ √ξ` and the insertion error is at most `ε/(8(m+1))`. The least such `M` is polynomial
> and the least `J` logarithmic in `(n+2)/ε`. Clip each ratio to the original interval and
> multiply. Its lower endpoint is at least `1/2`, so the absolute log error is at most `ε/4`,
> sufficient for relative error `ε`.

and the statement of Theorem 1.1(1): "For rational `|t_e| ≤ 1/d` of either sign, the time for
`Z_I` is polynomial in the input length and `1/ε`."

## Definitions

* `dartList n m Δ`: an explicit complete list of the darts `XDart (Fin n) (Fin m) Δ` of the port
  expansion (`mem_dartList`; its length is `dartCount n m Δ`, `FinalSizes.length_dartList`).
* `ansQ`, `mansQ`: the rational answers of a signed list and of a mixture at one coordinate (the
  real answers `Lists.ans`, `Lists.mans` are their casts, proved in `FinalParams.lean`).
* The parameters, in closed form (`d = Δ − 1`):
  - `portCount n Δ = n Δ` (the paper's `N`, the number of ports),
  - `dartCount n m Δ = 2 (n (Δ − 1) + m)` (the paper's `D`, the number of darts),
  - `turnBound n m Δ = D²` (the paper's `A`, an upper bound for the number of turns),
  - `errDen n m Δ = 16 d² N A (m + 1)` (so that `ξ = (ε / errDen)^{d+1}`),
  - `kPar n m Δ ε = ⌈errDen / ε⌉` (a natural number with `1/kPar ≤ ε / errDen`),
  - `Mpar n m Δ ε = 4 d² D · kPar^Δ` (`≥ 4 d² D / ξ`),
  - `Lpar n m Δ ε = 1 + Δ (⌊log₂ kPar⌋ + 1)` and `Jpar n m Δ ε = d · Lpar` (so that
    `(1 − 1/d)^{2J} ≤ 4^{−Lpar} ≤ 1 / (4 kPar^Δ) ≤ ξ/4`).
* `insHat G ok hΔ M J k`: the estimate `R̂_k = 1 + Q_{c₀b₀} [F̂_{b₀}({x})]_{c₀}` of the `k`th insertion
  ratio, read from the stored table (`Table.tblStored`, level `1`, dart `b₀`) of the rational port
  network `rawNet G ok k` with the parameters `M`, `J` and the dart list `dartList`.
* `clip d r = max (1 − 1/d) (min (1 + 1/d) r)`.
* **`isingAlg G Δ ε`**: if `3 ≤ Δ` and `G.Fits Δ` (maximum degree at most `Δ`, checked
  computably), the product over the insertions `k = 0, …, m − 1` of `clip d (insHat … k)` with
  `M = Mpar n m Δ ε`, `J = Jpar n m Δ ε`; otherwise the sentinel `0`.
* Entry points: `isingArray rows Δ ε` on a raw array of rows `(u, v, t_uv)`, and
  `isingSimple G t Δ ε` on a `SimpleGraph (Fin n)` with decidable adjacency and rational
  parameters on `Sym2 (Fin n)` (its edge list `simpleEdges G`: the pairs `u < v` with `G.Adj u v`).

## Deviations

* The paper rounds `ε` down to a power of two; we do not.  Instead `M` and `J` are computed from the
  natural number `kPar = ⌈errDen / ε⌉ ≥ errDen / ε`; the paper's inequalities
  `M ≥ 4 d² D / ξ` and `(1 − 1/d)^{2J} ≤ ξ/4` hold for these closed forms (`FinalParams.lean`).
  They are not the least such `M`, `J`.
* The paper's `A` ("the possible turns") is replaced by the upper bound `D²`; the paper's `N` is the
  number of ports `n Δ` (the vertex count of the expanded graph).
* On invalid input (`Δ < 3` or a vertex of degree `> Δ`) the algorithm returns `0`.  For
  `ε ≤ 0` it returns some rational number (no claim).
* The product over the insertions is a `List.prod` over `List.finRange m` (equal to the
  `Finset` product, `Fin.prod_univ_def`).
-/

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Ising

open CriticalCounting.Ising CriticalCounting.Ising.Proposal WeightedMultigraph

namespace Final

open Lists Table

/-! ### The dart list -/

/-- The internal edges of the port expansion: `(v, i)` with `v < n`, `i < Δ − 1`. -/
def internalList (n Δ : ℕ) : List (Fin n × Fin (Δ - 1)) :=
  (List.finRange n).flatMap fun v => (List.finRange (Δ - 1)).map fun i => (v, i)

/-- The edges of the port expansion: internal edges, then external edges. -/
def edgeList (n m Δ : ℕ) : List ((Fin n × Fin (Δ - 1)) ⊕ Fin m) :=
  (internalList n Δ).map Sum.inl ++ (List.finRange m).map Sum.inr

/-- **An explicit complete list of the darts** of the port expansion. -/
def dartList (n m Δ : ℕ) : List (XDart (Fin n) (Fin m) Δ) :=
  (edgeList n m Δ).flatMap fun s => [(s, true), (s, false)]

theorem mem_internalList {n Δ : ℕ} (p : Fin n × Fin (Δ - 1)) : p ∈ internalList n Δ := by
  simp [internalList, List.mem_flatMap, List.mem_finRange]

theorem mem_edgeList {n m Δ : ℕ} (s : (Fin n × Fin (Δ - 1)) ⊕ Fin m) : s ∈ edgeList n m Δ := by
  rcases s with p | e
  · exact List.mem_append_left _ (List.mem_map.2 ⟨p, mem_internalList p, rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.2 ⟨e, List.mem_finRange e, rfl⟩)

/-- **Completeness of the dart list.** -/
theorem mem_dartList {n m Δ : ℕ} (a : XDart (Fin n) (Fin m) Δ) : a ∈ dartList n m Δ := by
  obtain ⟨s, σ⟩ := a
  refine List.mem_flatMap.2 ⟨s, mem_edgeList s, ?_⟩
  cases σ <;> simp

/-! ### Rational answers -/

section Answers

variable {V D : Type*} [DecidableEq V] [DecidableEq D]

/-- The rational answer of a signed list to the set `S`, at the coordinate `e`. -/
def ansQ (N : TurnNet V D ℚ) : SList D → Finset V → D → ℚ
  | [], _, _ => 0
  | (a, σ) :: L, S, e => if N.head a ∈ S then (if e = a then sgnK σ else 0) else ansQ N L S e

/-- The rational answer of a mixture to the set `S`, at the coordinate `e`. -/
def mansQ (N : TurnNet V D ℚ) (m : Mix D) (S : Finset V) (e : D) : ℚ :=
  (m.map fun p => p.1 * ansQ N p.2 S e).sum

end Answers

/-! ### The parameters (closed forms) -/

/-- The number of ports `N = n Δ` (vertices of the expanded graph). -/
def portCount (n Δ : ℕ) : ℕ := n * Δ

/-- The number of darts `D = 2 (n (Δ − 1) + m)` of the expanded graph. -/
def dartCount (n m Δ : ℕ) : ℕ := 2 * (n * (Δ - 1) + m)

/-- The bound `A = D²` on the number of turns. -/
def turnBound (n m Δ : ℕ) : ℕ := dartCount n m Δ ^ 2

/-- `16 d² N A (m + 1)`: the denominator in `ξ = (ε / (16 d² N A (m+1)))^{d+1}`. -/
def errDen (n m Δ : ℕ) : ℕ := 16 * (Δ - 1) ^ 2 * portCount n Δ * turnBound n m Δ * (m + 1)

/-- `kPar = ⌈16 d² N A (m+1) / ε⌉`. -/
def kPar (n m Δ : ℕ) (ε : ℚ) : ℕ := ⌈(errDen n m Δ : ℚ) / ε⌉₊

/-- The compression size `M = 4 d² D · kPar^Δ` (`≥ 4 d² D / ξ` since `Δ = d + 1`). -/
def Mpar (n m Δ : ℕ) (ε : ℚ) : ℕ := 4 * (Δ - 1) ^ 2 * dartCount n m Δ * kPar n m Δ ε ^ Δ

/-- `L = 1 + Δ (⌊log₂ kPar⌋ + 1)`, so that `4^L ≥ 4 kPar^Δ`. -/
def Lpar (n m Δ : ℕ) (ε : ℚ) : ℕ := 1 + Δ * (Nat.log 2 (kPar n m Δ ε) + 1)

/-- The number of iterations `J = d · L` (so that `(1 − 1/d)^{2J} ≤ 4^{−L}`). -/
def Jpar (n m Δ : ℕ) (ε : ℚ) : ℕ := (Δ - 1) * Lpar n m Δ ε

/-! ### One insertion, clipping, and the product -/

variable {n m : ℕ}

/-- **The estimate of the `k`th insertion ratio**:
`R̂_k = 1 + Q_{c₀b₀} [F̂_{b₀}({x})]_{c₀}` with `x = (fst k, 0)`, `c₀ = (inr k, false)`,
`b₀ = (inl (fst k, 0), true)`, where `F̂_{b₀}({x})` is the answer to `{x}` of the level-`1`
mixture for `b₀` in the stored table of the network `rawNet G ok k`. -/
def insHat (G : QMultigraph (Fin n) (Fin m)) {Δ : ℕ} (ok : G.Fits Δ) (hΔ : 2 ≤ Δ) (M J : ℕ)
    (k : Fin m) : ℚ :=
  1 + (rawNet G ok k).Q (insArr k) (insDep G hΔ k) *
    mansQ (rawNet G ok k)
      (fetch [] (tblStored (rawNet G ok k) (insPort G hΔ k) (insDep G hΔ k) M J (dartList n m Δ) 1)
        (insDep G hΔ k))
      {insPort G hΔ k} (insArr k)

/-- Clip to the interval `[1 − 1/d, 1 + 1/d]`. -/
def clip (d : ℕ) (r : ℚ) : ℚ := max (1 - 1 / (d : ℚ)) (min (1 + 1 / (d : ℚ)) r)

/-- **The Ising algorithm.** On a rational multigraph with vertices `Fin n` and edges `Fin m`, a
degree bound `Δ` and an accuracy `ε`: if `3 ≤ Δ` and every vertex has degree at most `Δ`, return
the product of the clipped estimates of the `m` insertion ratios (parameters `Mpar`, `Jpar`);
otherwise return `0`. -/
def isingAlg (G : QMultigraph (Fin n) (Fin m)) (Δ : ℕ) (ε : ℚ) : ℚ :=
  if h : 3 ≤ Δ ∧ G.Fits Δ then
    ((List.finRange m).map fun k =>
      clip (Δ - 1) (insHat G h.2 (by omega) (Mpar n m Δ ε) (Jpar n m Δ ε) k)).prod
  else 0

/-! ### Entry points -/

/-- The multigraph of a raw array of rows `(u, v, t_uv)`. -/
def arrayGraph (rows : Array (Fin n × Fin n × ℚ)) : QMultigraph (Fin n) (Fin rows.size) where
  fst k := rows[k].1
  snd k := rows[k].2.1
  t k := rows[k].2.2

/-- **The algorithm on a raw array** of rows `(u, v, t_uv)` (parallel edges and loops allowed). -/
def isingArray (rows : Array (Fin n × Fin n × ℚ)) (Δ : ℕ) (ε : ℚ) : ℚ :=
  isingAlg (arrayGraph rows) Δ ε

/-- The edge list of a simple graph on `Fin n`: the pairs `(u, v)` with `u < v` and `G.Adj u v`, in
lexicographic order. -/
def simpleEdges (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : List (Fin n × Fin n) :=
  ((List.finRange n).flatMap fun u => (List.finRange n).map fun v => (u, v)).filter
    fun p => decide (p.1 < p.2 ∧ G.Adj p.1 p.2)

/-- The rational multigraph of a simple graph with parameters `t` on `Sym2 (Fin n)`. -/
def simpleGraphQ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t : Sym2 (Fin n) → ℚ) :
    QMultigraph (Fin n) (Fin (simpleEdges G).length) where
  fst k := ((simpleEdges G)[k]).1
  snd k := ((simpleEdges G)[k]).2
  t k := t s(((simpleEdges G)[k]).1, ((simpleEdges G)[k]).2)

/-- **The algorithm on a simple graph** with rational edge parameters. -/
def isingSimple (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t : Sym2 (Fin n) → ℚ) (Δ : ℕ)
    (ε : ℚ) : ℚ :=
  isingAlg (simpleGraphQ G t) Δ ε

end Final

end CriticalCounting.Walks.Ising
