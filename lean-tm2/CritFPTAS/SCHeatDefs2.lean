import CritFPTAS.SCHeatDefs
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# SC-HEAT, definitions of the `h2u` sub-nodes (v3, round-2 planning; sorry-free)

Obligation `scheat`; design log `formalization/reports/SCHEAT-design.md` §14. This module holds
**only fixed definitions** (and three one-line facts about them) used by the frozen sub-node
statements of `SCHeatNodes2.lean`, which split the open node `h2u` (heat §§1–2, C-3 §§2–3) into
parallel pieces. No frozen statement or definition of `SCHeatDefs` changes.

* **Angles and secant weights** (heat (H7): "Interpolate from baseline to posterior along a straight
  line in the child angles. Let `w_{vi}` be the integral of `√(p_parent p_child)` on this
  segment"): `angY p = artanh √p` (heat (H4): "the angle `Y(u)=artanh√u`"), the segment
  `secLine`, the secant weight `secWt` of an abstract row (`= h2u_secW` of the round-1 file
  `SCHeatN_h2u.lean`, by `rfl`), and the secant weight `secW S lam l β v i` of the edge
  `v → v ++ [i]` at the level data `β`: baseline child angles `Y(p_{v i})`, posterior child angles
  `Y(p*_{v i}(β))`, parent activity `λ_v`. The route product of the main tests, heat (H8)
  "`B_v=∏_{ai∈[o,v]}w_{ai}` at the assignment", is `SCAng.pathW (secW S lam l β) γ`.
* **The (H6) transfer factor** of C-3 Lemma A(b):
  "`π_{vc}:=p_v(∏_{k≠c}sup H_k)(sup H_v+diam H_v)sup H_v`", "with sup and diam taken over the
  support of the data law". `Hsup`/`Hinf` are the maximum/minimum of `H_u(β)` over all level data
  `β ⊆ level S l` (every such `β` has positive probability: level sites are pairwise
  non-adjacent). `piF S lam l u = p_u (∏_k max(1, sup H_{uk})) (2 sup H_u − inf H_u) sup H_u`; the
  child product runs over all slots (`max 1` makes it dominate every `∏_{k≠c}`), and
  `2 sup − inf = sup + diam`.
* **The remainder rate** of C-3 Lemma B's proof: "`e_t=E_{v_t}|H_{v_t}−1|+max_kE_k|H_k−1|`", in the
  `L²` form `heatE = √V_v + Σ_k √V_{vk}` with `V_u = E_u(H_u−1)²` under the descendant law of `u`
  (`heatV`; the quantity of the frozen `h4b`). `E|X| ≤ √(E X²)` makes `heatE ≥ e_t`.

Reused: `SCRP.angA`, `SCAng.pathW` (not restated), `SCHeat.occMsg`, `postMsg`, `Hrat`, `hcE`,
`subtree`, `lev`, `level`; Mathlib `Real.artanh`, `intervalIntegral`, `Finset.sup'`, `Finset.inf'`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCHeat

open CritFPTAS CritFPTAS.SCAng CritFPTAS.SCRP CritFPTAS.SCAn.Poisson

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### Angles and the secant weights of heat (H7) -/

/-- The angle `Y(p) = artanh √p` (heat.md (H4): "comparing the messages in the angle
`Y(u)=artanh√u`"). -/
def angY (p : ℝ) : ℝ := Real.artanh (Real.sqrt p)

/-- The straight segment in child angles from `y0` (baseline) to `y1` (posterior). -/
def secLine (y0 y1 : α → ℝ) (τ : ℝ) : α → ℝ := fun i => y0 i + τ * (y1 i - y0 i)

/-- The secant weight of an abstract row with parent activity `lam`:
`∫₀¹ tanh(angA λ (Y(τ))) tanh(Y_i(τ)) dτ = ∫₀¹ √(p_parent(τ) p_i(τ)) dτ`. -/
def secWt (lam : ℝ) (y0 y1 : α → ℝ) (i : α) : ℝ :=
  ∫ τ in (0 : ℝ)..1, Real.tanh (angA lam (secLine y0 y1 τ)) * Real.tanh (secLine y0 y1 τ i)

/-- **The secant weight `w_{vi}(β)`** of heat (H7) on the edge `v → v ++ [i]` at the level data
`β`: from the baseline child angles `Y(p_{vj})` to the posterior child angles `Y(p*_{vj}(β))`. -/
def secW (S : Finset (List α)) (lam : List α → ℝ) (l : ℕ) (β : Finset (List α)) (v : List α)
    (i : α) : ℝ :=
  secWt (lam v) (fun j => angY (occMsg S lam (v ++ [j])))
    (fun j => angY (postMsg S lam l β (v ++ [j]))) i

/-! ### The (H6) transfer factor of C-3 Lemma A(b) -/

/-- `sup H_u` over all level data `β ⊆ level S l`. -/
def Hsup (S : Finset (List α)) (lam : List α → ℝ) (l : ℕ) (u : List α) : ℝ :=
  (level S l).powerset.sup' (powerset_nonempty _) (fun β => Hrat S lam l β u)

/-- `inf H_u` over all level data `β ⊆ level S l`. -/
def Hinf (S : Finset (List α)) (lam : List α → ℝ) (l : ℕ) (u : List α) : ℝ :=
  (level S l).powerset.inf' (powerset_nonempty _) (fun β => Hrat S lam l β u)

/-- **The (H6) transfer factor** `π_u = p_u (∏_k max(1, sup H_{uk})) (sup H_u + diam H_u) sup H_u`
(C-3 Lemma A(b), with sup and diam over the support of the data law). -/
def piF (S : Finset (List α)) (lam : List α → ℝ) (l : ℕ) (u : List α) : ℝ :=
  occMsg S lam u * (∏ k, max 1 (Hsup S lam l (u ++ [k]))) *
    (2 * Hsup S lam l u - Hinf S lam l u) * Hsup S lam l u

/-! ### The remainder rate of C-3 Lemma B -/

/-- `V_u = E_u (H_u − 1)²` under the descendant law of `u` (the quantity of `h4b`). -/
def heatV (S : Finset (List α)) (lam : List α → ℝ) (l : ℕ) (u : List α) : ℝ :=
  hcE (subtree S u) lam (fun J => (Hrat S lam l (lev l J) u - 1) ^ 2)

/-- **The remainder rate** `e_v = √V_v + Σ_k √V_{vk}` (C-3 Lemma B's proof,
"`e_t=E_{v_t}|H_{v_t}−1|+max_kE_k|H_k−1|`", in `L²` form). -/
def heatE (S : Finset (List α)) (lam : List α → ℝ) (l : ℕ) (v : List α) : ℝ :=
  Real.sqrt (heatV S lam l v) + ∑ k, Real.sqrt (heatV S lam l (v ++ [k]))

/-! ### Proved facts about the definitions -/

lemma Hrat_le_Hsup (S : Finset (List α)) (lam : List α → ℝ) {l : ℕ} {β : Finset (List α)}
    (hβ : β ⊆ level S l) (u : List α) : Hrat S lam l β u ≤ Hsup S lam l u :=
  le_sup' (fun β => Hrat S lam l β u) (mem_powerset.2 hβ)

lemma Hinf_le_Hrat (S : Finset (List α)) (lam : List α → ℝ) {l : ℕ} {β : Finset (List α)}
    (hβ : β ⊆ level S l) (u : List α) : Hinf S lam l u ≤ Hrat S lam l β u :=
  inf'_le (fun β => Hrat S lam l β u) (mem_powerset.2 hβ)

lemma Hinf_le_Hsup (S : Finset (List α)) (lam : List α → ℝ) (l : ℕ) (u : List α) :
    Hinf S lam l u ≤ Hsup S lam l u :=
  (Hinf_le_Hrat S lam (empty_subset _) u).trans (Hrat_le_Hsup S lam (empty_subset _) u)

end CritFPTAS.SCHeat
