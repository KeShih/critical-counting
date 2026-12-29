import CritFPTAS.d6phiDefs

/-!
# d6phi node `filter_d` (Lemma F (d), departure) — proved by the round-1 planner

Frozen statement: `lean/CritFPTAS/SCPhiNodes.lean`, theorem `Filter.filter_d` (v1). Proved here as
`Filter.N.filter_d` with the verbatim type; `may_assume`: none.

Source (R04 §3): "For every genuine leg A issued at i with `|A| > n(A)`, writing `n = n(A)`:
`a_{n+1} ∉ {v_{i+n−1}, v_{i+n+1}}` (`v_{−1}` is void)."

This proof also checks the v1 repair P1 of the statement review: with the v0 `FFacts` the first
conjunct was refuted (`scratch/d6phirev/FilterCounter.lean`, `not_filter_d`); the new fields
`span_le` and `obs_end` (R04 §1.1–§1.2) are exactly what the backbone-end case uses.

## Proof

1. `natRun_max`: if `n = n(A)` and `n + 1 < |A|`, then not (`a_{n+1} = v_{i+n+1}` and `i+n+1 ≤ N`).
2. `natRun_prefix`: `a_r = v_{i+r}` for `r ≤ n(A)` (legs start at the issuer).
3. First conjunct: by (1) the only remaining case is `i + n ≥ N`. Then `N ∈ Obs` (`obs_end`), the
   owner is free, so (D2) gives `pos + G₀ + 1 ≤ N` (`span_le`, (D3)); hence `n ≥ 1`, the leg is on
   the successor slot (R04 Lemma A, `filterA_runs`), the row is D, (I2) gives
   `n ≤ s_i − i − β`, and (D4*) at the obstacle `N` gives `s_i ≤ N`: contradiction with `β ≥ 1`.
4. Second conjunct: `n = 0` is (I1a); for `n ≥ 1`, `a_{n−1} = v_{i+n−1}` by (2), and
   `a_{n+1} = a_{n−1}` contradicts (I1c) (`A` is a simple walk).
-/

namespace CritFPTAS.SC.Phi.Filter.N

variable {V : Type*} [DecidableEq V]

/-- Maximality of the natural run. -/
private theorem filter_d_natRun_max (v : ℕ → V) (N : ℕ) :
    ∀ (A : List V) (i : ℕ), natRun v N i A + 1 < A.length →
      ¬ (A[natRun v N i A + 1]? = some (v (i + natRun v N i A + 1)) ∧
        i + natRun v N i A + 1 ≤ N)
  | [], _, h => by simp at h
  | [_], _, h => by simp [natRun] at h
  | a :: b :: rest, i, h => by
      by_cases hc : b = v (i + 1) ∧ i + 1 ≤ N
      · have e : natRun v N i (a :: b :: rest) = natRun v N (i + 1) (b :: rest) + 1 := by
          simp only [natRun]; rw [if_pos hc]
        rw [e] at h ⊢
        have h' : natRun v N (i + 1) (b :: rest) + 1 < (b :: rest).length := by
          simp only [List.length_cons] at h ⊢; omega
        have ih := filter_d_natRun_max v N (b :: rest) (i + 1) h'
        have e1 : i + (natRun v N (i + 1) (b :: rest) + 1) + 1 =
            i + 1 + natRun v N (i + 1) (b :: rest) + 1 := by omega
        rw [e1]
        simpa only [List.getElem?_cons_succ] using ih
      · have e : natRun v N i (a :: b :: rest) = 0 := by
          simp only [natRun]; rw [if_neg hc]
        rw [e]
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Nat.add_zero, zero_add]
        exact hc

/-- The natural run follows the backbone. -/
private theorem filter_d_natRun_prefix (v : ℕ → V) (N : ℕ) :
    ∀ (A : List V) (i : ℕ), A.head? = some (v i) →
      ∀ r ≤ natRun v N i A, A[r]? = some (v (i + r))
  | [], _, h, _, _ => by simp at h
  | [a], i, h, r, hr => by
      simp only [natRun, Nat.le_zero] at hr
      subst hr
      simpa using h
  | a :: b :: rest, i, h, r, hr => by
      by_cases hc : b = v (i + 1) ∧ i + 1 ≤ N
      · have e : natRun v N i (a :: b :: rest) = natRun v N (i + 1) (b :: rest) + 1 := by
          simp only [natRun]; rw [if_pos hc]
        rw [e] at hr
        cases r with
        | zero => simpa using h
        | succ s =>
          have ih := filter_d_natRun_prefix v N (b :: rest) (i + 1) (by simp [hc.1]) s (by omega)
          rw [List.getElem?_cons_succ, ih]
          congr 2
          omega
      · have e : natRun v N i (a :: b :: rest) = 0 := by
          simp only [natRun]; rw [if_neg hc]
        rw [e, Nat.le_zero] at hr
        subst hr
        simpa using h

/-- **Lemma F (d) — departure** (R04 §3: "For every genuine leg A issued at i with `|A| > n(A)`,
writing `n = n(A)`: `a_{n+1} ∉ {v_{i+n−1}, v_{i+n+1}}` (`v_{−1}` is void)"). -/
theorem filter_d (X : FGeom V) {Dc G0 β : ℕ} (hX : X.FFacts Dc G0 β) (r : X.Row) (A : List V)
    (hA : A ∈ X.legs r) (hlong : X.nrun r A + 1 < A.length) :
    A[X.nrun r A + 1]? ≠ some (X.v (X.pos r + X.nrun r A + 1)) ∧
      (1 ≤ X.pos r + X.nrun r A → A[X.nrun r A + 1]? ≠ some (X.v (X.pos r + X.nrun r A - 1))) := by
  have hn : X.nrun r A = natRun X.v X.N (X.pos r) A := rfl
  have hhead := hX.leg_head r A hA
  refine ⟨fun hEq => ?_, fun h1 hEq => ?_⟩
  · -- the backbone-end case is the only one left by maximality
    have hmax := filter_d_natRun_max X.v X.N A (X.pos r) (by rw [← hn]; exact hlong)
    rw [← hn] at hmax
    have hend : X.N < X.pos r + X.nrun r A + 1 := by
      by_contra hle
      exact hmax ⟨hEq, by omega⟩
    -- the owner is a free word whose span is at distance `≥ G₀ + 1` from the obstacle `N`
    have hpos : X.pos r ≤ X.ω (X.owner r) := (hX.d3 r).2
    have hpos' : X.α (X.owner r) ≤ X.pos r := (hX.d3 r).1
    have hspan := hX.span_le (X.owner r)
    have hNobs := hX.obs_end.2
    have hd2 := hX.d2_obs (X.owner r) X.N (hX.d3_free r) hNobs
    have hG0 := hX.c_G0
    have hDc := hX.c_Dc
    have hβ := hX.c_β
    have hlt : X.pos r + G0 + 1 ≤ X.N := by omega
    -- so the natural run is positive and the leg lies on the successor slot of a D row
    have hpos1 : 1 ≤ X.nrun r A := by omega
    have hslot : A ∈ X.succSlot r := by
      by_contra hns
      have := (Filter.filterA_runs X hX r A hA).1 hns
      omega
    have hD := hX.succ_D r A hslot
    have hi2 := hX.i2 r A hslot
    have hstop := hX.d4_obs r X.N hD hNobs (by omega)
    omega
  · -- the backward departure
    by_cases h0 : X.nrun r A = 0
    · rw [h0] at hEq h1
      have := hX.i1a r A hA (by omega)
      simp only [Nat.add_zero, zero_add] at hEq
      exact this hEq
    · have hpre := filter_d_natRun_prefix X.v X.N A (X.pos r) hhead (X.nrun r A - 1)
        (by rw [← hn]; omega)
      have e : X.pos r + (X.nrun r A - 1) = X.pos r + X.nrun r A - 1 := by omega
      rw [e] at hpre
      have hnd := (hX.i1c r A hA).1
      have hne := List.nodup_iff_getElem?_ne_getElem?.mp hnd (X.nrun r A - 1) (X.nrun r A + 1)
        (by omega) hlong
      exact hne (by rw [hpre, hEq])

end CritFPTAS.SC.Phi.Filter.N
