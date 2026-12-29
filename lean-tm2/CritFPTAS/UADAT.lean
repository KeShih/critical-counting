import CritFPTAS.PublicTableBall
import CritFPTAS.ScaleMain
import CritFPTAS.UADATAssemble

/-!
# UA → DA, DAz on public tables (algorithm.md §3) — restated node `UA-DA-T`

Source: `proof/algorithm.md` §3, paragraphs "Set a cutoff `H₀ = C log((2n+2)/s)`" and "There is a
second unknown `DAz`", together with the moment facts of the first paragraph of §3 and scale.md §6.

This file restates the UA→DA conversion against the faithful public-table contact ball
(`PublicTable.lean`, GAPS.md P17), replacing `UADA.ua_to_da`, which is stated for the view-only class
`InGauge` and the superseded `ApproxHyp`.

* `InGaugeL P tabs N f` — **per-level gauge**: at every level `t`, the level-`t` values of `f` are
  the level-`t` values of a function of gauge at most `N` on the level-`t` table `tabs t`.  The
  approximation hypothesis provides one table per level ("for each `t` and `s` … on such a public
  table"), so the learner's prediction spaces are per level.
* `TableRes C a CJ n s 𝔗` — the resource clauses of `ApproxHypT` for one table, spelled out.
* `ua_to_da_T` **(UA-DA-T)** — from HYP-M and `ApproxHypT`: the HYP-M local table `tab` with its
  moment bound, and a per-level table construction `tabs` (constants before the graph) with the
  same kind of resources, such that in every directed problem, for every rational `D⁺` in the
  damping sandwich and every `s ∈ (0, 1/2)`, there are predictions `(a, v)` with `a(∅) = 1`, of
  per-level gauge `e^{C L}`, approximating the exact pair `(DA, DAz)` for `b = tableFactor tab`
  within `s` at every level (`LevelApprox`).

The proof (cutoff `H₀`, the `D/U` multiplier realised by two rounded partial-sum counters, the
companion `DAz` via a live child and (A1), the final trial block moved to the preceding step) is
the content of the node and is not discharged here.
-/

namespace CritFPTAS

open Finset

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- **Per-level gauge** on a family of level tables: for every level `t` there is a function of
gauge at most `N` on the table `tabs t` whose level-`t` values are those of `f`. -/
def InGaugeL (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d) (N : ℝ) (f : Fn d) : Prop :=
  ∀ t : ℕ, ∃ g : Fn d, InGaugeT P (tabs t) N g ∧ ∀ w : Word d t, g t w = f t w

/-- The resource clauses of `ApproxHypT` for one table: at most `C` trials, tuples of length at
most `C·L`, explicit supports and law entries of at most `e^{C·L}` tuples resp. bits, and (A2) with
exponent `a` and a majorant of row and column sums at most `CJ` (`L = scaleL n s`). -/
def TableRes [Fintype V] (C a CJ : ℝ) (n : ℕ) (s : ℝ) (𝔗 : PublicTable V d) : Prop :=
  (𝔗.k : ℝ) ≤ C ∧ 𝔗.TupleLenLE ⌊C * scaleL n s⌋₊ ∧ 𝔗.SuppCardLE ⌊gaugeExp C n s⌋₊ ∧
    𝔗.LawBitsLE ⌊gaugeExp C n s⌋₊ ∧ ∃ J : V → V → ℝ, RowColBounded J CJ ∧ 𝔗.A2 a J

/-- **UA-DA-T** (`proof/algorithm.md` §3).  HYP-M and the approximation hypothesis on public
tables give the HYP-M local table `tab` (with `MomentBound` in every directed problem) and a
per-level public-table construction `tabs`, with constants `C, a, CJ` fixed before the graph, such
that in every directed problem on at most `n` vertices, for every rational `D⁺` in the damping
sandwich and every `s ∈ (0, 1/2)`:
* every level table `tabs P Dp n s t` satisfies the resource clauses `TableRes C a CJ n s`;
* there are predictions `(a, v)` with `a(∅) = 1`, both of per-level gauge `e^{C·L}`, approximating
  the exact pair `(DA, DAz) = (exactA b, exactV b)` for `b = tableFactor tab` within `s` in every
  level norm. -/
theorem ua_to_da_T {d : ℕ} (hd : 2 ≤ d) (hHYPM : HYPM d hd) (hAH : ApproxHypT d hd) :
    ∃ (r : ℕ) (tab : LocalTable d r) (K C a CJ : ℝ)
      (tabs : ∀ {V : Type} [Fintype V] [DecidableEq V],
        DirectedProblem V d → (V → ℚ) → ℕ → ℝ → ℕ → PublicTable V d),
      1 ≤ K ∧ 0 ≤ C ∧ 0 < a ∧ 0 ≤ CJ ∧
      (∀ (V : Type) [DecidableEq V] (P : DirectedProblem V d),
        MomentBound (P.toTree hd) K (P.tableFactor tab)) ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ)
        (n : ℕ) (s : ℝ), 0 < s → s < 1 / 2 → P.S.card ≤ n →
        P.DampSandwich (fun v => (Dp v : ℝ)) n →
        (∀ t, TableRes C a CJ n s (tabs P Dp n s t)) ∧
        ∃ av vv : Fn d, av 0 (hroot d) = 1 ∧
          InGaugeL P (tabs P Dp n s) (gaugeExp C n s) av ∧
          InGaugeL P (tabs P Dp n s) (gaugeExp C n s) vv ∧
          LevelApprox (P.toTree hd) (P.tableFactor tab) av vv s := by
  exact ua_to_da_T_assembled hd hHYPM hAH

end CritFPTAS
