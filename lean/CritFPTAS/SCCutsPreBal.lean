import CritFPTAS.Probe2LAYOUTTree

/-!
# CUTS-PRE (obligation `sccutspre`): node SC-CUTS.BAL, promoted (sorry-free, PROVED)

`reports/simplify/probe2/LAYOUT-VERDICT.md` §6.1: "**SC-CUTS.BAL.** Promote `PTree.bal`, `mn_bal`,
`mx_bal_le_min`, `bal_balanced`, `cap_balanced`, `Balanced.sub` and `restrict_ratio`." This module
imports the probe module `CritFPTAS.Probe2LAYOUTTree` (sha256 `528c0f96…`, Mathlib only, sorry-free,
adjudicated in LAYOUT-VERDICT §4, not in the root) and restates the seven facts under the CUTS-PRE
namespace, each proved by the probe theorem of the same name. The coordinator splices
`Probe2LAYOUTTree` together with this module.

Source (`cuts.md:47`): "To ensure balance, at each old interior vertex `v` mark all its descendants
`4ρ(v)` steps below it, where `ρ(v)` is its shortest old remaining leaf distance, then stop at the
first applicable mark. … At an uncut `v`, earlier ancestors impose a common cap `a` on the remaining
depth, possibly infinite. Descendants cannot impose stops closer than `ρ(v)`. Thus the new minimum is
`min(a, ρ(v))`, and the maximum at most `min(a, 4ρ(v))`. Capping an already balanced tree at any
common depth also preserves balance."

The model is the uniform slot tree `PTree n` (arity `n+1`); LAYOUT-VERDICT §1.2: "BAL does not use the
arity, and the forward restriction has `d` slots", and `restrict_ratio` is the root step of the
forward restriction. These are the tools of the construction node `cut_orig` (the realization of a
graph cut as a slot tree is part of that node).
-/

namespace CritFPTAS.SCCutsPre.Bal

open CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree

/-- **Lemma BAL** (`cuts.md:47`): the balancing procedure gives a `4`-balanced tree. -/
theorem bal_balanced {n : ℕ} (t : PTree n) (a : ℕ) : Balanced 4 (bal a t) :=
  PTree.bal_balanced t a

/-- The new minimum is `min(a, ρ)` (`cuts.md:47`). -/
theorem mn_bal {n : ℕ} (t : PTree n) (a : ℕ) : mn (bal a t) = min a (mn t) :=
  PTree.mn_bal t a

/-- The new maximum is at most `min(a, 4ρ)` (`cuts.md:47`). -/
theorem mx_bal_le_min {n : ℕ} (t : PTree n) (a : ℕ) : mx (bal a t) ≤ min a (4 * mn t) :=
  PTree.mx_bal_le_min t a

/-- Capping a balanced tree at a common depth keeps it balanced (`cuts.md:47`). -/
theorem cap_balanced {n K : ℕ} (hK : 1 ≤ K) (t : PTree n) (D : ℕ) (h : Balanced K t) :
    Balanced K (cap D t) :=
  PTree.cap_balanced hK t D h

/-- Subtrees of a balanced tree are balanced. -/
theorem balanced_sub {n K : ℕ} {t : PTree n} (p : List (Fin (n + 1))) {s : PTree n}
    (h : Balanced K t) (hs : PTree.sub t p = some s) : Balanced K s :=
  PTree.Balanced.sub p h hs

/-- Dropping root slots keeps the ratio (the forward branch). -/
theorem restrict_ratio {K mx mn mx' mn' : ℕ} (hb : mx ≤ K * mn) (h1 : mx' ≤ mx) (h2 : mn ≤ mn') :
    mx' ≤ K * mn' :=
  PTree.restrict_ratio hb h1 h2

end CritFPTAS.SCCutsPre.Bal
