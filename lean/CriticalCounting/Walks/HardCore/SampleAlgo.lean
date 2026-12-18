import CriticalCounting.Walks.HardCore.SampleGram
import CriticalCounting.Walks.Average

/-!
# Walks/HardCore/SampleAlgo: the sample `ν_t` (computable construction)

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §3.1,
"Computing the sample" (`paper/critical-counting-walks.tex` l. 252–255):

> Construct a separate sample for each final depth `t`. Put `k = 4l`. …
> Process prefixes from left to right, keeping lists conditional on their current dart in the
> nominal chain. Keep the exact mass of each dart, discarding missing moves but ignoring deletions
> in this mass. To advance, mix lists by the corresponding reverse transition probabilities and
> append the new dart. Skip zero-mass darts. Compress by Lemma 1.1, or keep the mixture unchanged
> when it has at most `M` terms. At step `s` all unconditional weights have denominator dividing
> `M d^s`, by induction using the exact nominal dart masses. Dead prefixes may be stored as a
> single zero item. Their mass stays in the mixture.
> … At the end discard dead paths without renormalizing.

## The algorithm (all definitions computable over `ℚ`)

* An item is a prefix (slot word `w : Word d s`) with its *unconditional* rational weight; a row
  is a dart with the list of items whose current dart (in the nominal chain) it is; `Rows V d s`
  is the list of rows at depth `s`.  The row weights add up to the exact nominal mass of the
  dart (dead prefixes are kept as ordinary items; their vectors are zero).
* `advRaw`, `advance`: append every slot `k` to every prefix of the row of `a`; a missing move
  (`nomC a k = none`) is discarded, otherwise the new item gets weight `c/d` and is filed under
  the new dart `nomC a k` (`groupK`, `SampleList.lean`).  This is the paper's mixing by reverse
  transition probabilities, written with unconditional weights.
* `compressRow M K L`: if `L` has at most `M` items, keep it (flag `true`); otherwise run the
  greedy of Lemma 1.1 (`herd`, `Walks/Average.lean`) on the conditional weights `c_i / mass` with
  the Gram matrix `K`, and return the `M` chosen prefixes with weight `mass / M` each (flag
  `false`).
* `stepRows`: advance and compress every row with the Gram matrix (3.7) of its dart
  (`gramC`, `SampleGram.lean`, suffix length `t − (s + 1)`); the flag is `true` iff no row was
  compressed.
* `runRows`, `sampleK`, **`sample`**: start from the single row `{(root dart, [(∅, 1)])}`, step
  `t` times, discard dead prefixes; output the list of `(live word, weight)` pairs and the flag
  `unchanged`.  `sample P s0 t l H M` uses `k = 4l` and `J₀ = 2^d B_k(H + 1)` (`J0`).
* `wfun out`: the weight function `w ↦ ∑_{(w, c) ∈ out} c` of an output list (the sample `ν_t`
  as a function on words; noncomputable, used in statements only).

## Deviations

* Rows are keyed by darts in an association list; rows are created only for darts that receive
  some prefix, so zero-mass darts never appear ("skip zero-mass darts").
* Identical prefixes are not merged and dead prefixes are not merged into a single zero item
  (both are allowed by the paper and change nothing in the analysis; the herd sees dead prefixes
  as zero vectors).
* The output is the list of all live items, possibly with repeated words; `wfun` adds their
  weights.
* The Gram matrix is computed exactly over `ℚ`, including the factor `1/J₀` (the reference
  implementation uses the common scale `J₀ d^{t−s}`, which does not change the greedy choices).
  The rounding variant of Lemma 1.1 (for `s ≤ √M` candidates) is not used.
* Incoming ports are computed by `bport` (first port carrying the previous vertex); the analysis
  identifies the process with `PortNumbering.runF` under `PortInj P`.
-/

namespace CriticalCounting.Walks.HardCore

open Finset CriticalCounting

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

namespace Sample

/-- An item: a prefix and its unconditional weight. -/
abbrev Item (d s : ℕ) := Word d s × ℚ

/-- Rows at depth `s`: each dart with the list of items currently at that dart. -/
abbrev Rows (V : Type*) (d s : ℕ) := List (Dart V d × List (Item d s))

variable (P : PortNumbering G d)

/-- Append every slot to every prefix; discard missing moves; key by the new dart. -/
def advRaw {s : ℕ} (R : Rows V d s) : List (Dart V d × Item d (s + 1)) :=
  R.flatMap fun aL => (List.finRange d).flatMap fun k =>
    (nomC P aL.1 k).elim [] fun b =>
      aL.2.map fun wc => (b, ((Fin.snoc wc.1 k : Word d (s + 1)), wc.2 / d))

/-- Advance all rows by one step (before compression). -/
def advance {s : ℕ} (R : Rows V d s) : Rows V d (s + 1) := groupK (advRaw P R)

/-- The total weight of a list of items. -/
def mass {s : ℕ} (L : List (Item d s)) : ℚ := (L.map Prod.snd).sum

/-- **Compression by Lemma 1.1** (or no change for at most `M` items; flag `true` = unchanged). -/
def compressRow {s : ℕ} (M : ℕ) (K : Word d s → Word d s → ℚ) (L : List (Item d s)) :
    List (Item d s) × Bool :=
  if L.length ≤ M then (L, true) else
    ((herd M (fun i : Fin L.length => L[i].2 / mass L) (fun i j => K L[i].1 L[j].1)).map
      (fun i => (L[i].1, mass L / M)), false)

/-- One step: advance, then compress every row with the Gram matrix (3.7) of its dart. -/
def stepRows (s0 : HState V d) (t k : ℕ) (J0 : ℚ) (M : ℕ) {s : ℕ} (R : Rows V d s) :
    Rows V d (s + 1) × Bool :=
  let C := (advance P R).map fun bL =>
    (bL.1, compressRow M (gramC P s0 k J0 bL.1 (t - (s + 1))) bL.2)
  (C.map fun x => (x.1, x.2.1), C.all fun x => x.2.2)

/-- The initial rows: the root dart with the empty prefix of weight one. -/
def initRows (s0 : HState V d) : Rows V d 0 := [((s0.x, s0.inc), [(Fin.elim0, 1)])]

/-- The rows after `s` steps, and whether every list was left unchanged so far. -/
def runRows (s0 : HState V d) (t k : ℕ) (J0 : ℚ) (M : ℕ) : (s : ℕ) → Rows V d s × Bool
  | 0 => (initRows s0, true)
  | s + 1 =>
    let p := runRows s0 t k J0 M s
    let q := stepRows P s0 t k J0 M p.1
    (q.1, p.2 && q.2)

/-- The sample at final depth `t` with parameters `k`, `J₀`, `M`: the live items and the flag. -/
def sampleK (s0 : HState V d) (t k : ℕ) (J0 : ℚ) (M : ℕ) : List (Word d t × ℚ) × Bool :=
  let p := runRows P s0 t k J0 M t
  (p.1.flatMap fun bL => bL.2.filter fun wc => (runC P s0 t wc.1).isSome, p.2)

/-- **The sample `ν_t`** for tests of order `l`, depth bound `H` and list size `M`
(`k = 4l`, `J₀ = 2^d B_k(H + 1)`). -/
def sample (s0 : HState V d) (t l H M : ℕ) : List (Word d t × ℚ) × Bool :=
  sampleK P s0 t (4 * l) (J0 d (4 * l) H) M

/-- The weight function of an output list. -/
noncomputable def wfun {t : ℕ} (out : List (Word d t × ℚ)) (w : Word d t) : ℝ :=
  ((out.filter fun p => p.1 = w).map fun p => (p.2 : ℝ)).sum

end Sample

end CriticalCounting.Walks.HardCore
