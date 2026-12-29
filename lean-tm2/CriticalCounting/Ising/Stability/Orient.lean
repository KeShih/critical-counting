import CriticalCounting.Ising.WalkNorm.Loss
import Mathlib.Data.Sym.Sym2

/-!
# Orientations of the components (§1.4)

Section 1.4 of *Critical Ising and Hard-Core Counting: compact self-contained proof*
(paper line 177):

> For a fixed plane tree shape, first drop ancestor masks and use canonical orientations of
> individual simple cycles.

The cycle functions of the formalization (`rR`, `marked`, `stepMass`) sum over oriented rooted
cycle words `c ∈ OCyc U x` with weight `½`: every simple cycle through `x` has exactly two
orientations from `x`. A component of a tree carries an *orientation weight* `κ c`; two choices
are used:

* `κ = ½` on both orientations (`orientOK_half`);
* `κ = canOr can`, the indicator of a *canonical orientation* `can` choosing exactly one of `c`
  and its reversal `revW c` (`orientOK_can`); such a choice exists (`canon`, `canon_spec`).

`OrientOK κ x` is the only property used later: for every nonnegative reversal-invariant cycle
function `h`, `∑_{c ∈ OCyc x} κ c h c ≤ ½ ∑_{c ∈ OCyc x} h c` (with equality in both cases).

## Main results

* `revW_ne`: an oriented simple cycle is never its own reversal (the closing link is
  nonbacktracking).
* `massProduct_revW`, `load_revW`: the product `∏_{v∈C} (1 − T v)⁻¹` and the load `∑_C a` do not
  depend on the orientation.
* `orientOK_half`, `orientOK_can`, `canon_spec`.

## Deviations

* The paper does not specify the canonical orientation; `canon` is a noncomputable choice
  (`Quot.out` on the unordered pair `{c, revW c}`), and every result is stated for an arbitrary
  admissible `κ`, so any computable canonical rule satisfying `orientOK_can`'s hypothesis can be
  used instead.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Ising.Stability

open CriticalCounting.Ising.Proposal WeightedMultigraph CriticalCounting.Ising.WalkNorm
open CriticalCounting.Ising.WalkNorm.Loss

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] {Δ : ℕ}
variable (H : WeightedMultigraph V E) (pf ps : E → Fin Δ) (U : Finset (V × Fin Δ))

local notation "X" => H.expand Δ pf ps

/-- **Admissible orientation weights** at `x`: nonnegative, and on reversal-invariant
nonnegative cycle functions they weigh the oriented cycles through `x` by at most `½`. -/
def OrientOK (κ : List (XDart V E Δ) → ℝ) (x : V × Fin Δ) : Prop :=
  (∀ c, 0 ≤ κ c) ∧ ∀ h : List (XDart V E Δ) → ℝ,
    (∀ c ∈ OCyc H pf ps U x, 0 ≤ h c ∧ h (revW c) = h c) →
      ∑ c ∈ OCyc H pf ps U x, κ c * h c ≤ (1 / 2) * ∑ c ∈ OCyc H pf ps U x, h c

/-- Both orientations, each with weight `½`. -/
theorem orientOK_half (x : V × Fin Δ) : OrientOK H pf ps U (fun _ => 1 / 2) x :=
  ⟨fun _ => by norm_num, fun h _ => by rw [mul_sum]⟩

open Classical in
/-- The indicator of a choice of orientations. -/
def canOr (can : List (XDart V E Δ) → Prop) (c : List (XDart V E Δ)) : ℝ :=
  if can c then 1 else 0

/-- An oriented simple cycle is not its own reversal: its closing link is nonbacktracking. -/
lemma revW_ne {x : V × Fin Δ} {c : List (XDart V E Δ)} (hc : c ∈ OCyc H pf ps U x) :
    revW c ≠ c := by
  intro h
  have hO := (mem_OCyc H pf ps).mp hc
  have hl := hO.link_last_first
  have e : (revW c).head? = c.head? := by rw [h]
  rw [revW, List.head?_reverse, List.getLast?_map, List.getLast?_eq_some_getLast hO.ne_nil,
    List.head?_eq_some_head hO.ne_nil] at e
  simp only [Option.map_some, Option.some.injEq] at e
  exact hl.2 e.symm

/-- **Canonical orientations**: if `can` picks exactly one of `c`, `revW c` for every oriented
cycle through `x`, its indicator is admissible (in fact `∑_{can} h = ½ ∑ h`). -/
theorem orientOK_can (can : List (XDart V E Δ) → Prop) (x : V × Fin Δ)
    (hcan : ∀ c ∈ OCyc H pf ps U x, (can (revW c) ↔ ¬ can c)) :
    OrientOK H pf ps U (canOr can) x := by
  classical
  refine ⟨fun c => by unfold canOr; split_ifs <;> norm_num, fun h hh => ?_⟩
  have e1 : ∑ c ∈ OCyc H pf ps U x, canOr can c * h c =
      ∑ c ∈ OCyc H pf ps U x with can c, h c := by
    rw [sum_filter]
    exact sum_congr rfl fun c _ => by unfold canOr; split_ifs <;> simp
  have e2 : ∑ c ∈ OCyc H pf ps U x with ¬ can c, h c =
      ∑ c ∈ OCyc H pf ps U x with can c, h c := by
    refine sum_nbij' revW revW ?_ ?_ ?_ ?_ ?_
    · intro c hc
      have hc' := mem_filter.mp hc
      exact mem_filter.mpr ⟨(mem_OCyc H pf ps).mpr ((mem_OCyc H pf ps).mp hc'.1).reverse,
        (hcan c hc'.1).mpr hc'.2⟩
    · intro c hc
      have hc' := mem_filter.mp hc
      exact mem_filter.mpr ⟨(mem_OCyc H pf ps).mpr ((mem_OCyc H pf ps).mp hc'.1).reverse,
        fun h' => (hcan c hc'.1).mp h' hc'.2⟩
    · intro c _; exact revW_revW c
    · intro c _; exact revW_revW c
    · intro c hc; exact (hh c (mem_filter.mp hc).1).2.symm
  have e3 := sum_filter_add_sum_filter_not (OCyc H pf ps U x) can h
  rw [e1, ← e3, e2]
  linarith

/-- A canonical orientation, chosen once for every unordered pair `{c, revW c}`. -/
def canon (c : List (XDart V E Δ)) : Prop :=
  (Quot.out (s(c, revW c) : Sym2 (List (XDart V E Δ)))).1 = c

/-- `canon` picks exactly one orientation of every oriented simple cycle. -/
theorem canon_spec {x : V × Fin Δ} {c : List (XDart V E Δ)} (hc : c ∈ OCyc H pf ps U x) :
    canon (revW c) ↔ ¬ canon c := by
  have hne := revW_ne H pf ps U hc
  have hs : (s(revW c, revW (revW c)) : Sym2 (List (XDart V E Δ))) = s(c, revW c) := by
    rw [revW_revW]; exact Sym2.eq_swap
  unfold canon
  rw [hs]
  obtain ⟨⟨a, b⟩, hab⟩ : ∃ p : List (XDart V E Δ) × List (XDart V E Δ),
      p = Quot.out (s(c, revW c) : Sym2 (List (XDart V E Δ))) := ⟨_, rfl⟩
  have hp : (s(a, b) : Sym2 (List (XDart V E Δ))) = s(c, revW c) := by
    have := Quot.out_eq (s(c, revW c) : Sym2 (List (XDart V E Δ)))
    rw [← hab] at this
    exact this
  rw [← hab]
  rcases Sym2.eq_iff.mp hp with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact ⟨fun h => absurd (h1.symm.trans h) hne.symm, fun h => absurd h1 h⟩
  · exact ⟨fun _ h => hne (h1.symm.trans h), fun _ => h1⟩

theorem orientOK_canon (x : V × Fin Δ) : OrientOK H pf ps U (canOr canon) x :=
  orientOK_can H pf ps U canon x fun _ hc => canon_spec H pf ps U hc

/-- The product `∏_{v∈C} (1 − T v)⁻¹` does not depend on the orientation. -/
lemma massProduct_revW {x : V × Fin Δ} {c : List (XDart V E Δ)} (hc : c ∈ OCyc H pf ps U x)
    (T : V × Fin Δ → ℝ) : massProduct H pf ps T (revW c) = massProduct H pf ps T c := by
  have hO := (mem_OCyc H pf ps).mp hc
  have e : ∀ d : List (XDart V E Δ), massProduct H pf ps T d =
      ((d.map (dartHead X)).map fun v => (1 - T v)⁻¹).prod := by
    intro d; rw [massProduct, List.map_map]; rfl
  rw [e, e, IsOCyc.heads_revW H pf ps U hO, IsOCyc.heads_eq H pf ps U hO]
  simp only [List.map_append, List.prod_append, List.map_reverse, List.prod_reverse]

/-- The load `∑_{v∈C} a v` does not depend on the orientation. -/
lemma load_revW {x : V × Fin Δ} {c : List (XDart V E Δ)} (hc : c ∈ OCyc H pf ps U x)
    (a : V × Fin Δ → ℝ) : load H pf ps a (revW c) = load H pf ps a c :=
  IsOCyc.sumR_revW H pf ps U ((mem_OCyc H pf ps).mp hc) a

end CriticalCounting.Ising.Stability

end
