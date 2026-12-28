import CritFPTAS.SCObsDefsPlan

/-!
# SC-OBS (obligation `scobs`): node `eRep_le` (node file)

Frozen statement: `CritFPTAS.SCObs.eRep_le` (`lean/CritFPTAS/SCObsNodes.lean:39`); report
`formalization/reports/SCOBS-design.md` §11.3 (node table, hint) and §12.eRep_le.
May assume: none.

**Source** (observations.md §1, last line, and preamble): "use the first estimate in (O3) and
boundedness of `e(v)`"; "the initial segment to index `a` is followed by a simple cycle. Bound by
twice the sum of `d^{-a} G_a` applied to the cycle weight and use the splice and (C1)".

**Proof.** A term of `e(v)` is a pair `(l, a)`: `l ∈ pfrom H v` a simple path `v = l_0, …, l_{m-1}`
(`m = |l|`), `a < m - 2`, and `l_{m-1} ∼ l_a`, of weight `d^{-(m+a)}`. With `x = l_a` it splits as
* the prefix `p = l.take (a+1) ∈ pfrom H v`, ending at `x`, weight `wd d p = d^{-a}`;
* the oriented simple cycle `s = l.drop (a+1) ∈ OC H x` (`x → l_{a+1} → ⋯ → l_{m-1} → x`,
  `|s| = m - 1 - a ≥ 2`), weight `cw d s = d^{-(m-a)}`.
The map `(l, a) ↦ (p, s)` is injective (`l = p ++ s`, `a = |p| - 1`) and
`d^{-(m+a)} ≤ d^{-m} = wd d p * cw d s`. Summing (`Walks.sum_le_of_inj`),
`e(v) ≤ Σ_{p ∈ pfrom v} wd d p Σ_{s ∈ OC (end p)} cw d s = 2 Σ_x G(v,x) D(x)` by `Walks.cycD_eq`,
`Walks.sum_pfrom'` and `Walks.greenFn_eq_pl`, and `Σ_x G(v,x) D(x) ≤ C` is the D-part of
walks.md (14), `Walks.green_cycle_bound_explicit` (the body of `CritFPTAS.green_cycle_bound`,
with `cycleSum` written out; `cycD` is the same expression).

Reuse (exact names): `Walks.pfrom`, `Walks.mem_pfrom`, `Walks.pl`, `Walks.sum_pfrom'`,
`Walks.greenFn_eq_pl`, `Walks.wd`, `Walks.OC`, `Walks.mem_OC`, `Walks.IsOC`, `Walks.cw`,
`Walks.cycD`, `Walks.cycD_eq`, `Walks.cycD_nonneg`, `Walks.greenFn_nonneg`, `Walks.dp`,
`Walks.mem_dp`, `Walks.sum_dp`, `Walks.sum_le_of_inj`, `Walks.wd_nonneg`, `Walks.cw_nonneg`,
`Walks.green_cycle_bound_explicit`; Mathlib `List.IsChain.take`, `List.IsChain.drop`,
`List.isChain_cons`, `List.drop_eq_getElem_cons`, `List.getLast?_drop`, `List.getD_eq_getElem`,
`pow_le_pow_of_le_one`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCObs.N

open Finset SimpleGraph Walks SCGreen SCClock

section eRep_le_helpers

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]

/-- The index set of the nonzero terms of `e(v)`: pairs `(l, a)`, `l ∈ pfrom H v`, `a < |l| - 2`,
with the closing step `last l ∼ l_a`. -/
def eRep_le_src (H : SimpleGraph V) [DecidableRel H.Adj] (v : V) : Finset (List V × ℕ) :=
  dp (pfrom H v) (fun l => (range (l.length - 2)).filter
    (fun a => H.Adj (l.getLast?.getD v) (l.getD a v)))

/-- The target: a simple path `p` from `v` and an oriented simple cycle through its end. -/
def eRep_le_tgt (H : SimpleGraph V) [DecidableRel H.Adj] (v : V) : Finset (List V × List V) :=
  dp (pfrom H v) (fun p => OC H (p.getLastD v))

/-- `e(v)` as a sum over `eRep_le_src`. -/
lemma eRep_le_eq_src (d : ℕ) (v : V) :
    eRep H d v = ∑ q ∈ eRep_le_src H v, ((d : ℝ)⁻¹) ^ (q.1.length + q.2) := by
  unfold eRep eRep_le_src
  rw [sum_dp]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_filter]

/-- The splitting map lands in the target. -/
lemma eRep_le_mapsTo {v : V} {q : List V × ℕ} (hq : q ∈ eRep_le_src H v) :
    (q.1.take (q.2 + 1), q.1.drop (q.2 + 1)) ∈ eRep_le_tgt H v := by
  obtain ⟨l, a⟩ := q
  show (l.take (a + 1), l.drop (a + 1)) ∈ eRep_le_tgt H v
  unfold eRep_le_src at hq
  rw [mem_dp] at hq
  dsimp only at hq
  obtain ⟨hl, ha⟩ := hq
  simp only [mem_filter, mem_range] at ha
  obtain ⟨ham, hadj⟩ := ha
  rw [mem_pfrom] at hl
  obtain ⟨h1, h2, h3⟩ := hl
  have hal : a < l.length := by omega
  have hne : l ≠ [] := ne_nil_of_head h1
  unfold eRep_le_tgt
  rw [mem_dp]
  -- the prefix ends at `x = l[a]`
  have htake : l.take (a + 1) = l.take a ++ [l[a]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hal]; rfl
  have hlastD : (l.take (a + 1)).getLastD v = l[a] := by
    rw [htake, List.getLastD_eq_getLast?, List.getLast?_append]; simp
  have hdropa : l.drop a = l[a] :: l.drop (a + 1) := List.drop_eq_getElem_cons hal
  refine ⟨?_, ?_⟩
  · -- the prefix is a simple path from `v`
    rw [mem_pfrom]
    refine ⟨?_, h2.sublist (List.take_sublist _ _), h3.take _⟩
    rcases l with _ | ⟨b, l⟩
    · exact absurd rfl hne
    · simpa using h1
  · -- the rest is an oriented simple cycle through `l[a]`
    rw [hlastD, mem_OC]
    have hch : (l.drop a).IsChain H.Adj := h3.drop a
    rw [hdropa, List.isChain_cons] at hch
    refine ⟨by rw [List.length_drop]; omega, ?_, hch.2, hch.1, ?_⟩
    · rw [← hdropa]; exact h2.sublist (List.drop_sublist _ _)
    · intro u hu
      rw [List.getLast?_drop, if_neg (by omega)] at hu
      have hgl : l.getLast?.getD v = u := by rw [hu]; rfl
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hal, Option.getD_some] at hadj
      rw [← hgl]; exact hadj

/-- The splitting map is injective on `eRep_le_src`. -/
lemma eRep_le_inj {v : V} {q q' : List V × ℕ} (hq : q ∈ eRep_le_src H v)
    (hq' : q' ∈ eRep_le_src H v)
    (h : (q.1.take (q.2 + 1), q.1.drop (q.2 + 1)) = (q'.1.take (q'.2 + 1), q'.1.drop (q'.2 + 1))) :
    q = q' := by
  obtain ⟨l, a⟩ := q
  obtain ⟨l', a'⟩ := q'
  unfold eRep_le_src at hq hq'
  rw [mem_dp] at hq hq'
  dsimp only at hq hq' h ⊢
  simp only [mem_filter, mem_range] at hq hq'
  simp only [Prod.mk.injEq] at h ⊢
  obtain ⟨ht, hd⟩ := h
  have hll : l = l' := by
    rw [← List.take_append_drop (a + 1) l, ← List.take_append_drop (a' + 1) l', ht, hd]
  subst hll
  refine ⟨rfl, ?_⟩
  have := congrArg List.length ht
  rw [List.length_take, List.length_take] at this
  omega

/-- The weight comparison: `d^{-(m+a)} ≤ d^{-a} d^{-(m-a)} = wd d p * cw d s`. -/
lemma eRep_le_weight {d : ℕ} (hd : 1 ≤ d) {v : V} {q : List V × ℕ}
    (hq : q ∈ eRep_le_src H v) :
    ((d : ℝ)⁻¹) ^ (q.1.length + q.2) ≤
      wd d (q.1.take (q.2 + 1)) * cw d (q.1.drop (q.2 + 1)) := by
  obtain ⟨l, a⟩ := q
  unfold eRep_le_src at hq
  rw [mem_dp] at hq
  dsimp only at hq ⊢
  simp only [mem_filter, mem_range] at hq
  have ham := hq.2.1
  have hd0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := by positivity
  have hd1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hd)
  unfold wd cw
  rw [List.length_take, List.length_drop, ← pow_add]
  exact pow_le_pow_of_le_one hd0 hd1 (by omega)

/-- **The bound** `e(v) ≤ 2 Σ_x G(v,x) D(x)`. -/
lemma eRep_le_cyc {d : ℕ} (hd : 1 ≤ d) (v : V) :
    eRep H d v ≤ 2 * ∑ x, greenFn H d v x * cycD H d x := by
  rw [eRep_le_eq_src]
  have key : ∑ q ∈ eRep_le_src H v, ((d : ℝ)⁻¹) ^ (q.1.length + q.2) ≤
      ∑ r ∈ eRep_le_tgt H v, wd d r.1 * cw d r.2 :=
    sum_le_of_inj (fun q => (q.1.take (q.2 + 1), q.1.drop (q.2 + 1)))
      (fun r _ => mul_nonneg (wd_nonneg d _) (cw_nonneg d _))
      (fun q hq => eRep_le_mapsTo hq)
      (fun q hq q' hq' h => eRep_le_inj hq hq' h)
      (fun q hq => eRep_le_weight hd hq)
  refine key.trans (le_of_eq ?_)
  unfold eRep_le_tgt
  rw [sum_dp]
  have h2 : ∀ p : List V, ∑ s ∈ OC H (p.getLastD v), wd d p * cw d s =
      wd d p * (2 * cycD H d (p.getLastD v)) := by
    intro p
    rw [← mul_sum, cycD_eq]; ring
  simp_rw [h2]
  rw [sum_pfrom' v v (fun y p => wd d p * (2 * cycD H d y)), mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_mul, ← greenFn_eq_pl]; ring

end eRep_le_helpers

/-- **Boundedness of `e`** (observations.md §1, last line: "use the first estimate in (O3) and
boundedness of `e(v)`"; preamble: "the initial segment to index `a` is followed by a simple cycle.
Bound by twice the sum of `d^{-a} G_a` applied to the cycle weight and use the splice and (C1)").
May assume: none (root: `green_cycle_bound`, `green_square_sum`). -/
theorem eRep_le {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
      [DecidableRel H.Adj], (∀ v, H.degree v ≤ d + 1) → ∀ v, eRep H d v ≤ C := by
  obtain ⟨C, hC⟩ := Walks.green_cycle_bound_explicit hd
  refine ⟨2 * max C 0, by positivity, ?_⟩
  intro V _ _ H _ hdeg v
  have h1 : ∑ x, greenFn H d v x * cycD H d x ≤ C := hC V H hdeg v
  calc eRep H d v ≤ 2 * ∑ x, greenFn H d v x * cycD H d x := eRep_le_cyc (by omega) v
    _ ≤ 2 * max C 0 := by
      have := le_max_left C 0
      linarith

/-- The same theorem under the name requested by the prover task (`eRep_le_proof`). -/
theorem eRep_le_proof {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
      [DecidableRel H.Adj], (∀ v, H.degree v ≤ d + 1) → ∀ v, eRep H d v ≤ C :=
  eRep_le hd

end CritFPTAS.SCObs.N
