import CriticalCounting.HardCore.History

/-!
# Join/Exchange: exchanging the two sites in log vacancies (paper §8, B3 S8.31–S8.32)

Paper (`critical-counting-walks.tex`, §8, end of "Joining two paths"):

> We may exchange the two sites and work in log vacancies `ℓ(Y) = −2 log cosh Y`. Indeed
> `q_y q_{v|y} = q_v q_{y|v}` for vacancy probabilities, also at coincident or deleted sites.

Blueprint B3 §6:

* **S8.31.** For `W ⊆ V` and `x ∈ V` let `q_x(W) = Z(W ∖ x)/Z(W)` (vacancy probability of `x` in
  `G[W]`; `= 1` if `x ∉ W`) and `ℓ_x(W) = log q_x(W)`. For all `a, v` (coincident or already
  deleted allowed) `q_a(W) q_v(W ∖ a) = Z(W ∖ {a,v})/Z(W) = q_v(W) q_a(W ∖ v)`, hence
  `ℓ_v(W ∖ a) − ℓ_v(W) = ℓ_a(W ∖ v) − ℓ_a(W)`; iterated along `a_1, …, a_m`
  (`W_t = W ∖ {a_1..a_t}`): `ℓ_v(W_m) − ℓ_v(W_0) = Σ_t [ℓ_{a_t}(W_{t−1} ∖ v) − ℓ_{a_t}(W_{t−1})]`,
  already deleted `a_t` contributing `0`.
* **S8.32.** `q_x(W) = sech² Y_x(W)`, i.e. `ℓ_x(W) = ℓ(Y_x(W))` with `ℓ(Y) = −2 log cosh Y`, and
  `ℓ = 0 = ℓ(0)` if `x ∉ W`.

## Lean

* `vac G lam W x = hcZ G lam (W.erase x) / hcZ G lam W`, `logVac = log ∘ vac`, `ell Y = −2 log cosh Y`.
* `vac_mul_vac`, `vac_exchange`, `logVac_exchange` (S8.31, any `a, v`, any `W`, `lam ≥ 0`).
* `exchSum` and `logVac_telescope` (the iterated identity, recursive form) and
  `logVac_telescope_sum` (the same as a sum over `t < m`, `W_t = W ∖ {a_0..a_{t−1}}`);
  `exch_term_of_not_mem` (already deleted sites contribute `0`), `exch_term_self` (coincident sites).
* `logVac_eq_ell` (S8.32): `ℓ_x(W) = ell (hcAngle G lam W x)` for **every** `x` (alive or not).
  `logVac_eq_ell_stAngle`: the same for the directed angle `stAngle` of a state, and
  `logVac_eq_ell_angF`: on a good state (predecessor erased) `ℓ_x(W) = ell (F(children))` (`gibbs`).

## Deviations

* None in content. The predecessor hypothesis of S8.32 is not needed for `ℓ_x(W) = ell(Y_x(W))`:
  the Lean angle `hcAngle` is the (undirected) occupation angle of `x` in `G[W]`; the hypothesis is
  only needed to identify it with the directed recursion `F` (`gibbs`), see `logVac_eq_ell_angF`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.Prop31.Join

open Finset Real CriticalCounting

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Vacancy probability `q_x(W) = Z(W ∖ x) / Z(W)` of `x` in `G[W]` (`= 1` if `x ∉ W`). -/
def vac (lam : ℝ) (W : Finset V) (x : V) : ℝ := hcZ G lam (W.erase x) / hcZ G lam W

/-- Log vacancy `ℓ_x(W) = log q_x(W)`. -/
def logVac (lam : ℝ) (W : Finset V) (x : V) : ℝ := Real.log (vac G lam W x)

/-- `ℓ(Y) = −2 log cosh Y`. -/
def ell (Y : ℝ) : ℝ := -2 * Real.log (cosh Y)

variable {G}

lemma vac_pos {lam : ℝ} (hlam : 0 ≤ lam) (W : Finset V) (x : V) : 0 < vac G lam W x :=
  div_pos (hcZ_pos hlam _) (hcZ_pos hlam _)

lemma vac_of_not_mem {lam : ℝ} (hlam : 0 ≤ lam) {W : Finset V} {x : V} (hx : x ∉ W) :
    vac G lam W x = 1 := by
  rw [vac, erase_eq_of_notMem hx, div_self (hcZ_pos hlam W).ne']

lemma logVac_of_not_mem {lam : ℝ} (hlam : 0 ≤ lam) {W : Finset V} {x : V} (hx : x ∉ W) :
    logVac G lam W x = 0 := by
  rw [logVac, vac_of_not_mem hlam hx, Real.log_one]

/-- **S8.31, product form**: `q_a(W) q_v(W ∖ a) = Z(W ∖ {a, v}) / Z(W)`. -/
theorem vac_mul_vac {lam : ℝ} (hlam : 0 ≤ lam) (W : Finset V) (a v : V) :
    vac G lam W a * vac G lam (W.erase a) v = hcZ G lam ((W.erase a).erase v) / hcZ G lam W := by
  have h1 := hcZ_pos (G := G) hlam (W.erase a)
  have h2 := hcZ_pos (G := G) hlam W
  rw [vac, vac]
  field_simp

/-- **S8.31 (exchange identity)**: `q_a(W) q_{v|a}(W) = q_v(W) q_{a|v}(W)`, for all `a, v`
(coincident or already deleted allowed). -/
theorem vac_exchange {lam : ℝ} (hlam : 0 ≤ lam) (W : Finset V) (a v : V) :
    vac G lam W a * vac G lam (W.erase a) v = vac G lam W v * vac G lam (W.erase v) a := by
  rw [vac_mul_vac hlam, vac_mul_vac hlam, erase_right_comm]

/-- **S8.31 in log vacancies**: `ℓ_v(W ∖ a) − ℓ_v(W) = ℓ_a(W ∖ v) − ℓ_a(W)`. -/
theorem logVac_exchange {lam : ℝ} (hlam : 0 ≤ lam) (W : Finset V) (a v : V) :
    logVac G lam (W.erase a) v - logVac G lam W v
      = logVac G lam (W.erase v) a - logVac G lam W a := by
  have h := congrArg Real.log (vac_exchange (G := G) hlam W a v)
  rw [Real.log_mul (vac_pos hlam _ _).ne' (vac_pos hlam _ _).ne',
    Real.log_mul (vac_pos hlam _ _).ne' (vac_pos hlam _ _).ne'] at h
  unfold logVac
  linarith

/-- An already deleted site contributes nothing: `a ∉ W ⇒ ℓ_a(W ∖ v) − ℓ_a(W) = 0`. -/
lemma exch_term_of_not_mem {lam : ℝ} (hlam : 0 ≤ lam) {W : Finset V} {a : V} (ha : a ∉ W)
    (v : V) : logVac G lam (W.erase v) a - logVac G lam W a = 0 := by
  rw [logVac_of_not_mem hlam ha, logVac_of_not_mem hlam (fun h => ha (mem_of_mem_erase h))]
  ring

/-- Coincident sites: `ℓ_v(W ∖ v) − ℓ_v(W) = −ℓ_v(W)`. -/
lemma exch_term_self {lam : ℝ} (hlam : 0 ≤ lam) (W : Finset V) (v : V) :
    logVac G lam (W.erase v) v - logVac G lam W v = - logVac G lam W v := by
  rw [logVac_of_not_mem hlam (notMem_erase v W)]
  ring

variable (G) in
/-- The right side of the iterated exchange identity along a deletion list `a_1, …, a_m`:
`Σ_t [ℓ_{a_t}(W_{t−1} ∖ v) − ℓ_{a_t}(W_{t−1})]`. -/
def exchSum (lam : ℝ) (W : Finset V) (v : V) : List V → ℝ
  | [] => 0
  | a :: l => (logVac G lam (W.erase v) a - logVac G lam W a) + exchSum lam (W.erase a) v l

/-- **S8.31 iterated**: `ℓ_v(W ∖ {a_1..a_m}) − ℓ_v(W) = Σ_t [ℓ_{a_t}(W_{t−1} ∖ v) − ℓ_{a_t}(W_{t−1})]`. -/
theorem logVac_telescope {lam : ℝ} (hlam : 0 ≤ lam) (W : Finset V) (v : V) (l : List V) :
    logVac G lam (W \ l.toFinset) v - logVac G lam W v = exchSum G lam W v l := by
  induction l generalizing W with
  | nil => simp [exchSum]
  | cons a l ih =>
    rw [sdiff_cons, exchSum, ← logVac_exchange hlam W a v, ← ih (W.erase a)]
    ring

/-- The iterated identity as a finite sum, with `a_t = l[t]` and `W_t = W ∖ {l[0], …, l[t−1]}`. -/
theorem logVac_telescope_sum {lam : ℝ} (hlam : 0 ≤ lam) (W : Finset V) (v : V) (l : List V) :
    logVac G lam (W \ l.toFinset) v - logVac G lam W v
      = ∑ t ∈ range l.length, (logVac G lam ((W \ (l.take t).toFinset).erase v) (l.getD t v)
          - logVac G lam (W \ (l.take t).toFinset) (l.getD t v)) := by
  rw [logVac_telescope hlam]
  induction l generalizing W with
  | nil => simp [exchSum]
  | cons a l ih =>
    rw [exchSum, ih (W.erase a), List.length_cons, Finset.sum_range_succ', add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun t _ => ?_
      simp only [List.take_succ_cons, List.getD_cons_succ, sdiff_cons]
    · simp

/-- **S8.32**: `ℓ_x(W) = ℓ(Y_x(W))` with `ℓ(Y) = −2 log cosh Y`, for every site `x`
(for `x ∉ W` both sides vanish). -/
theorem logVac_eq_ell {lam : ℝ} (hlam : 0 ≤ lam) (W : Finset V) (x : V) :
    logVac G lam W x = ell (hcAngle G lam W x) := by
  rw [logVac, vac, ← sech_sq_hcAngle hlam, ell, Real.log_pow, Real.log_inv]
  push_cast
  ring

lemma ell_zero : ell 0 = 0 := by simp [ell]

/-- S8.32 for the directed angle of a state. -/
theorem logVac_eq_ell_stAngle {d : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (s : HState V d) :
    logVac G lam s.S s.x = ell (PortNumbering.stAngle G lam (some s)) :=
  logVac_eq_ell hlam s.S s.x

/-- S8.32 with the directed recursion: on a good state (vertex alive, predecessor erased)
`ℓ_x(W) = ℓ(F(Y(child_1), …, Y(child_d)))`. -/
theorem logVac_eq_ell_angF {d : ℕ} (P : PortNumbering G d) {lam : ℝ} (hlam : 0 ≤ lam)
    {s : HState V d} (hs : P.Good s) :
    logVac G lam s.S s.x = ell (angF lam (fun k => PortNumbering.stAngle G lam (P.child s k))) := by
  rw [logVac_eq_ell hlam, P.gibbs hlam hs]

end CriticalCounting.Walks.Prop31.Join
