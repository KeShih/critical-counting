import CritFPTAS.IntegDefs
import CritFPTAS.ScaleMain

/-!
# Public tables and the contact ball (algorithm.md §2) — the P17 / task F restatement

Source: `proof/algorithm.md` §2 ("Which functions can be learned"), verbatim:

> A public table at a departure is a fixed bounded number of independent trials. A trial draws a
> tuple of vertices using a rational law depending on the graph, time, incoming dart and raw letter
> (the order and the chosen position). It reports the addresses and, for each of them, the move type
> at that vertex in the strict past, or the empty value. Move types include the incoming dart and raw
> letter but no timestamp. … One matrix at each departure reads all trials jointly, also seeing the
> current raw data. Trials at different departures are conditionally independent given the raw path.
> Each matrix and each of the two endpoint vectors has operator or Euclidean norm at most one.
> Average the scalar product over the draws for each raw path. These functions form the contact
> ball. A function has gauge at most `N` if it lies in `N` times this ball. … Mixtures with sum of
> absolute weights at most `N` also have gauge at most `N` …
>
> For `s ∈ (0,1/2)` put `L = log((2n+2)/s)`. Require the tables to be deterministically
> constructible in `exp(O_d(L))` bit operations, with tuples of length `O_d(L)`. For fixed `a > 0`
> and a nonnegative matrix `J` of uniformly bounded row and column sums require
> `∑_trials E[e^{a|T|} 1_{v ∈ T}] ≤ J_{uv}` (A2) at every possible departure from `u`, uniformly
> over raw data and time. … Deterministic reads in a fixed radius are allowed.

**Why this file exists (GAPS.md P17; Codex-Remote's F review `ctr_wYoF4YTUa84mWEJ82kD0`).**
`IntegDefs.IsContactReading` indexes its matrices and draw law only by the radius-`r` isomorphism
view `BallView d r` and the raw letter.  Two histories can have identical view sequences while a
source table's reading `1{H_t(v) ≠ ∅}` separates them (the eight-vertex diamond), so the old class
is strictly smaller than the source's contact ball and the old `ApproxHyp` strictly stronger than
the source hypothesis.  This file gives the faithful class:

* `MoveType V d = Option V × Letter d` — the incoming dart (its tail; `none` at the root) and the raw
  letter, no timestamp.
* `DirectedProblem.pastType P w v` — `H_t(v)`: the move type of `v`'s departure in the strict past of
  the history `w`, or `none`.
* `PublicTable V d` — `k` trials; trial `i` at the departure `(t, pred, cur, ℓ)` draws a tuple
  `T : List V` from a rational probability law with an explicit finite support.
* `tableStep` / `tableAgg` — the draw-averaged contraction at a live history: the matrix is indexed
  by the time, the incoming dart `(pred, cur)`, the raw letter and the joint trial outcome (the
  addresses with their past types).  By conditional independence of trials at different departures
  the draw average of the product is the product of the per-step averages.
* `IsTableReading`, `InGaugeT` — the contact ball of the table and its gauge (finite mixtures).
* Resource predicates for the hypothesis: number of trials, tuple length, explicit support size
  (the explicit-construction reading of "constructible in `exp(O_d(L))` bit operations"), (A2) with a
  row/column-bounded majorant.
* `ApproxHypT` — the approximation hypothesis on a public table, quantified as in the source: the
  damping radius and exponent large enough, constants fixed before the graph, the table a fixed
  function of the problem data, `D⁺` ranging over the damping sandwich only.

Constructibility of the table in `exp(O_d(L))` bit operations is **not** captured (see the
docstring of `ApproxHypT` and GAPS.md P17): only the explicit size clauses are.
-/

namespace CritFPTAS

open Finset
open scoped RealInnerProductSpace

/-- A move type: the tail of the incoming dart (`none` at the root) and the raw letter. -/
abbrev MoveType (V : Type*) (d : ℕ) := Option V × Letter d

/-- One trial's report: each drawn address with its move type in the strict past (or `none`). -/
abbrev TrialReport (V : Type*) (d : ℕ) := List (V × Option (MoveType V d))

namespace DirectedProblem

variable {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- `H_t(v)`: the move type of the departure of `v` in the strict past of the history `w` (the most
recent one if there were several, which cannot happen on live histories), or `none`. -/
def pastType : ∀ {t : ℕ}, Word d t → V → Option (MoveType V d)
  | 0, _, _ => none
  | _ + 1, w, v =>
    match P.run (Fin.tail w) with
    | some st => if st.cur = v then some (st.pred, w 0) else pastType (Fin.tail w) v
    | none => pastType (Fin.tail w) v

end DirectedProblem

/-- A **public table**: `k` trials; trial `i` at the departure with time `t`, incoming-dart tail
`p`, current vertex `c` and raw letter `ℓ` draws a tuple `T : List V` from the rational probability
law `law i t p c ℓ`, supported on the explicit finite set `supp i t p c ℓ`. -/
structure PublicTable (V : Type*) (d : ℕ) where
  k : ℕ
  supp : Fin k → ℕ → Option V → V → Letter d → Finset (List V)
  law : Fin k → ℕ → Option V → V → Letter d → List V → ℚ
  law_nonneg : ∀ i t p c ℓ T, 0 ≤ law i t p c ℓ T
  law_supp : ∀ i t p c ℓ T, T ∉ supp i t p c ℓ → law i t p c ℓ T = 0
  law_sum : ∀ i t p c ℓ, ∑ T ∈ supp i t p c ℓ, law i t p c ℓ T = 1

namespace PublicTable

variable {V : Type*} [DecidableEq V] {d : ℕ} (𝔗 : PublicTable V d)

/-- The table with no trials (only deterministic reads of the current raw data). -/
def empty (V : Type*) (d : ℕ) : PublicTable V d where
  k := 0
  supp := fun i => Fin.elim0 i
  law := fun i => Fin.elim0 i
  law_nonneg := fun i => Fin.elim0 i
  law_supp := fun i => Fin.elim0 i
  law_sum := fun i => Fin.elim0 i

/-- Every drawn tuple has length at most `m`. -/
def TupleLenLE (m : ℕ) : Prop :=
  ∀ i t p c ℓ T, T ∈ 𝔗.supp i t p c ℓ → T.length ≤ m

/-- Every trial law has an explicit support of at most `N` tuples. -/
def SuppCardLE (N : ℕ) : Prop :=
  ∀ i t p c ℓ, (𝔗.supp i t p c ℓ).card ≤ N

/-- Every law entry has numerator and denominator of at most `B` bits. -/
def LawBitsLE (B : ℕ) : Prop :=
  ∀ i t p c ℓ T, (𝔗.law i t p c ℓ T).num.natAbs ≤ 2 ^ B ∧ (𝔗.law i t p c ℓ T).den ≤ 2 ^ B

/-- **(A2)** with exponent `a` and majorant `J`: at every departure from `u` (any time, incoming
dart and raw letter), `∑_trials E[e^{a|T|} 1_{v ∈ T}] ≤ J u v`.  (The source asks this "at every
possible departure"; quantifying over all `(t, p, u, ℓ)` is a mild strengthening, harmless because a
table may put the point mass on `[]` at impossible departures, which contributes `0`.) -/
def A2 (a : ℝ) (J : V → V → ℝ) : Prop :=
  ∀ t p u ℓ v, ∑ i, ∑ T ∈ 𝔗.supp i t p u ℓ,
    (𝔗.law i t p u ℓ T : ℝ) * Real.exp (a * T.length) * (if v ∈ T then 1 else 0) ≤ J u v

end PublicTable

/-- A nonnegative matrix with row and column sums at most `CJ`. -/
def RowColBounded {V : Type*} [Fintype V] (J : V → V → ℝ) (CJ : ℝ) : Prop :=
  (∀ u v, 0 ≤ J u v) ∧ (∀ u, ∑ v, J u v ≤ CJ) ∧ (∀ v, ∑ u, J u v ≤ CJ)

section Reading

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- Matrices of a table reading: indexed by the time, the incoming dart `(pred, cur)`, the raw
letter and the joint report of the `k` trials. -/
abbrev TableMats (V : Type*) (d k : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  ℕ → Option V → V → Letter d → (Fin k → TrialReport V d) → E →L[ℝ] E

/-- The report of the drawn tuples `T` at the history `w`: each address with its past type. -/
def DirectedProblem.report (P : DirectedProblem V d) {k t : ℕ} (w : Word d t)
    (T : Fin k → List V) : Fin k → TrialReport V d :=
  fun i => (T i).map (fun a => (a, P.pastType w a))

/-- One step of a table reading at the history `w` with raw letter `ℓ`: the draw average
`∑_T ∏_i law_i(T_i) • M(t, pred, cur, ℓ, report(T))` (independent trials), and the identity on
dead histories. -/
noncomputable def tableStep (P : DirectedProblem V d) (𝔗 : PublicTable V d) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (M : TableMats V d 𝔗.k E)
    {t : ℕ} (w : Word d t) (ℓ : Letter d) : E →L[ℝ] E :=
  match P.run w with
  | some st =>
    ∑ T ∈ Fintype.piFinset (fun i => 𝔗.supp i t st.pred st.cur ℓ),
      (∏ i, (𝔗.law i t st.pred st.cur ℓ (T i) : ℝ)) • M t st.pred st.cur ℓ (P.report w T)
  | none => ContinuousLinearMap.id ℝ E

/-- The aggregate vector of a table reading along a history. -/
noncomputable def tableAgg (P : DirectedProblem V d) (𝔗 : PublicTable V d) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u : E) (M : TableMats V d 𝔗.k E) :
    (t : ℕ) → Word d t → E
  | 0, _ => u
  | t + 1, w => tableStep P 𝔗 M (Fin.tail w) (w 0) (tableAgg P 𝔗 u M t (Fin.tail w))

/-- `g` is a **reading of the public table `𝔗`**: one contraction product with unit endpoints whose
matrices are indexed by time, incoming dart, raw letter and the joint trial report, averaged over
the independent draws. -/
def IsTableReading (P : DirectedProblem V d) (𝔗 : PublicTable V d) (g : Fn d) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E) (u v : E)
    (M : TableMats V d 𝔗.k E),
    ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧ (∀ t p c ℓ o, ‖M t p c ℓ o‖ ≤ 1) ∧
    ∀ t (w : Word d t), g t w = ⟪v, tableAgg P 𝔗 u M t w⟫

/-- `f` has **gauge at most `N` on the table `𝔗`**: a finite mixture of table readings with
absolute weights summing to at most `N`. -/
def InGaugeT (P : DirectedProblem V d) (𝔗 : PublicTable V d) (N : ℝ) (f : Fn d) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℝ) (g : ι → Fn d),
    (∑ i, |c i| ≤ N) ∧ (∀ i, IsTableReading P 𝔗 (g i)) ∧
      ∀ t (w : Word d t), f t w = ∑ i, c i * g i t w

end Reading

/-- **APPROX-HYP on public tables** (`proof/algorithm.md` §2, with `U` from `scale.md` §6 taken
"large enough in its damping exponent and radius", `pivots.md` §3).

For every large enough damping radius `rb` and then every large enough damping exponent `bexp`,
there are constants `C, a > 0, CJ` and a table construction `tab` — all fixed before the graph — such
that for every directed problem on at most `n` vertices, every **rational** `D⁺` in the damping
sandwich ("Choose rational `D⁺`", scale.md §6), every level `t` and every `s ∈ (0, 1/2)`, with
`L = scaleL n s`:
* the table `tab P Dp n t s` has at most `C` trials, tuples of length at most `C·L`, explicit
  supports of at most `e^{C·L}` tuples, law entries of at most `e^{C·L}` bits, and satisfies (A2)
  with exponent `a` and a majorant of row and column sums at most `CJ`;
* `UA` has an approximation of gauge `e^{C·L}` on that table with `L²(μ_t)` error at most `s`.

**Known gap (faithfulness, recorded in GAPS.md P17):** the source also requires the tables to be
*deterministically constructible in `exp(O_d(L))` bit operations*.  Here `tab` is an arbitrary
function; the explicit size clauses (support, length, bits) are necessary for such a construction
but do not imply it.  The constructibility clause cannot be expressed honestly by an existential
`TimeM` value (its charge is free); it needs either the deep-embedded costed language (`CPROG`) or
the concrete readout table as a fixed definition with a TimeM mirror.  Until then `ApproxHypT` is
weaker than the source hypothesis in this one respect, and the source's Proposition (approximation
hypothesis ⇒ deterministic FPTAS) is derivable from it only for the accuracy part, not the running
time of the table construction. -/
def ApproxHypT (d : ℕ) (hd : 2 ≤ d) : Prop :=
  ∃ rb₀ : ℕ, ∀ rb : ℕ, rb₀ ≤ rb → ∃ bexp₀ : ℕ, ∀ bexp : ℕ, bexp₀ ≤ bexp →
    ∃ (C a CJ : ℝ) (tab : ∀ {V : Type} [Fintype V] [DecidableEq V],
        DirectedProblem V d → (V → ℚ) → ℕ → ℕ → ℝ → PublicTable V d),
      0 ≤ C ∧ 0 < a ∧ 0 ≤ CJ ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ)
        (n t : ℕ) (s : ℝ), 0 < s → s < 1 / 2 → P.S.card ≤ n →
        P.DampSandwich (fun v => (Dp v : ℝ)) n →
        ((tab P Dp n t s).k ≤ C ∧
          (tab P Dp n t s).TupleLenLE ⌊C * scaleL n s⌋₊ ∧
          (tab P Dp n t s).SuppCardLE ⌊gaugeExp C n s⌋₊ ∧
          (tab P Dp n t s).LawBitsLE ⌊gaugeExp C n s⌋₊ ∧
          (∃ J : V → V → ℝ, RowColBounded J CJ ∧ (tab P Dp n t s).A2 a J)) ∧
        ∃ fa : Fn d, InGaugeT P (tab P Dp n t s) (gaugeExp C n s) fa ∧
          (P.toTree hd).levelNormSq
            (fun tt w => fa tt w -
              (P.toTree hd).exactA (P.dampStep (fun v => (Dp v : ℝ)) rb bexp) tt w) t ≤ s ^ 2

end CritFPTAS
