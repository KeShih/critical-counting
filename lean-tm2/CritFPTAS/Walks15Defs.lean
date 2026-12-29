import CritFPTAS.WalksCycleFull
import CritFPTAS.WalksDisp
import CritFPTAS.WalksUpperA
import CritFPTAS.WalksUpperC
import CritFPTAS.ScaleDampCycle

/-!
# WALKS-15: definitions (walks.md (15) and the path-cost conventions of (T2))

Source: `proof/walks.md` line 3 (the walk), §2 lines 112–132 ((14), (15)) and line 203; the
binding (T2) quantifier convention of `LOCAL_WORKFLOW.md` §6 and
`lastproof-archive/key-reviews/T2-*`. Design report: `reports/WALKS15-design.md`.

## The walk model (reused, `WalksModel.lean`, `WalksPhi.lean`, `WalksDisp.lean`)

From a **vertex start** at `a` the walk takes a uniform first step among `d+1` ports and then a
uniform step among the `d` nonreverse ports; a missing or repeated arrival ends the display.
A live prefix is a list `l = [X_t, …, X_1, X_0]` (newest first, `X_0 = a`), `l ∈ liveSet G a`.

* `liveWt d l = Pr(P_t = l)` (unnormalized: the original subprobability of reaching time
  `t = |l| - 1`), `= (d+1)⁻¹ d^{-(t-1)}` for `t ≥ 1`;
* `disp G d l = liveWt d l - Σ_{fresh u} liveWt d (u :: l) = Pr(stopped display = l)`
  (`sum_disp`: these add up to one).

## New definitions

* `chargeDH G d v = D(v) + H(v)` (`cycD`, `Hc` of `WalksCycleA.lean`, as in `green_cycle_H_bound`).
* `pathSum f l = Σ_{v ∈ l} f(v)`.
* `vertE G d a t F = E[1_{t<T} F(P_t)] = Σ_{live l, |l| = t+1} liveWt(l) F(l)`: fixed vertex start,
  fixed horizon, **unnormalized** (never conditioned on `t < T`).
* `unifE G d t F = n⁻¹ Σ_a vertE G d a t F`: uniform vertex start (`n = |V|`).
* `stopE G d a F = E F(stopped display) = Σ_l disp(l) F(l)`.
* **Dart starts** (walks.md line 3, "At a dart start, exclude the incoming port on the first step as
  well"). Start `x`, incoming tail `p` (an actual neighbour). The first step avoids `p`; the tail `p`
  is **not** initially visited (T2 review c3), so it may occur later in the display. The displays
  are the live prefixes from `x` whose first step is not to `p` (`dartSet`), with
  `dartWt d l = d^{-(|l|-1)}` and stopped law `dartDisp`.
* The words model (`DirectedProblem`, scale.md §6): `bareChargeDH`, `liveChargeDH` are `D + H`
  (in `G[S]`) at the current vertex of a bare-live, resp. live, history, `0` on dead histories.
-/

namespace CritFPTAS
namespace Walks

open Finset

section defs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The charge `D(v) + H(v)` of walks.md (14)/(15). -/
noncomputable def chargeDH (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (v : V) : ℝ :=
  cycD G d v + Hc G d v

/-- `Σ_{v ∈ l} f(v)` (a live display has no repeated vertex). -/
def pathSum {W : Type*} (f : W → ℝ) (l : List W) : ℝ := (l.map f).sum

/-- Fixed vertex start, fixed horizon `t`, original (unnormalized) path masses:
`E[1_{t<T} F(P_t)] = Σ_{l live from a, |l| = t+1} liveWt(l) F(l)`. -/
noncomputable def vertE (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (a : V) (t : ℕ)
    (F : List V → ℝ) : ℝ :=
  ∑ l ∈ (liveSet G a).filter (fun l => l.length = t + 1), liveWt d l * F l

/-- Uniform vertex start: `n⁻¹ Σ_a vertE G d a t F` (walks.md (30), (35)). -/
noncomputable def unifE (G : SimpleGraph V) [DecidableRel G.Adj] (d t : ℕ) (F : List V → ℝ) : ℝ :=
  (Fintype.card V : ℝ)⁻¹ * ∑ a, vertE G d a t F

/-- Expectation over the stopped display from a vertex start: `Σ_l Pr(P = l) F(l)`. -/
noncomputable def stopE (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (a : V)
    (F : List V → ℝ) : ℝ :=
  ∑ l ∈ liveSet G a, disp G d l * F l

/-- Displays of a dart start at `x` with incoming tail `p`: live prefixes from `x` whose first step
(the second vertex `X_1`) is not `p`. The tail is not initially visited. -/
noncomputable def dartSet (G : SimpleGraph V) [DecidableRel G.Adj] (x p : V) : Finset (List V) :=
  (liveSet G x).filter (fun l => l.reverse[1]? ≠ some p)

/-- `Pr(dart-start display begins with l) = d^{-(|l|-1)}`. -/
noncomputable def dartWt {W : Type*} (d : ℕ) (l : List W) : ℝ := ((d : ℝ)⁻¹) ^ (l.length - 1)

/-- Admissible continuations at a dart-start display: the incoming tail is excluded only on the
first step. -/
noncomputable def dartFresh (G : SimpleGraph V) [DecidableRel G.Adj] (p : V) (l : List V) :
    Finset V :=
  if l.length = 1 then (freshNbrs G l).erase p else freshNbrs G l

/-- `Pr(stopped dart-start display = l)`. -/
noncomputable def dartDisp (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (p : V) (l : List V) :
    ℝ :=
  dartWt d l - ∑ u ∈ dartFresh G p l, dartWt d (u :: l)

/-- Fixed dart start, fixed horizon `t`, original path masses. -/
noncomputable def dartE (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (x p : V) (t : ℕ)
    (F : List V → ℝ) : ℝ :=
  ∑ l ∈ (dartSet G x p).filter (fun l => l.length = t + 1), dartWt d l * F l

/-- Expectation over the stopped dart-start display. -/
noncomputable def dartStopE (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (x p : V)
    (F : List V → ℝ) : ℝ :=
  ∑ l ∈ dartSet G x p, dartDisp G d p l * F l

end defs

end Walks

namespace DirectedProblem

variable {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- The charge `D(v_s) + H(v_s)` (cycles and path pairs of `G[S]`) at the current vertex of a
bare-live history; `0` on bare-dead histories. -/
noncomputable def bareChargeDH [Fintype V] : Fn d := fun _ w =>
  match P.bareRun w with
  | some bs => Walks.chargeDH P.GS d bs.cur
  | none => 0

/-- The same charge at the current vertex of a live history of the ordered deletion walk; `0` on
dead histories. -/
noncomputable def liveChargeDH [Fintype V] : Fn d := fun _ w =>
  match P.run w with
  | some st => Walks.chargeDH P.GS d st.cur
  | none => 0

end DirectedProblem

end CritFPTAS
