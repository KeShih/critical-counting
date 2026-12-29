import CritFPTAS.engaDefsEng

/-!
# enga node `step_error` (Node E-STEP: one cut of Theorem 2)

Frozen statement: `lean/CritFPTAS/EngANodes.lean`, theorem `CritFPTAS.EngA.step_error` (v1);
its type is `P_step_error` (`engaDefsEng.lean`). Proved here as `N.step_error`, assuming the
frozen nodes `extend_sum` (`P_extend_sum`) and `herdPool_error` (`P_herdPool_error`) as explicit
hypotheses (report §12.5.3, `may_assume`).

Source (contact.md §5.2, proof steps 2–4 of Theorem 2): "the potential changes by at most
`Σ_u m_u /√M ≤ (mass)/√M`; the mass does not increase."

## Proof

`step I M j r recs = (groupK Lc).flatMap (herdPool I M r ·.1 ·.2)` with
`Lc = recs.flatMap (extend I j)` (the candidates, keyed by their new state).

1. **Split by pools.** `pot (j+1) r (step …) = Σ_pools pot (j+1) r (herdPool pool)` (sum over a
   `flatMap`); by `sum_groupK`, `Σ_pools Σ_{c ∈ pool} m·w·exInt (j+1) r u c.E =
   Σ_{p ∈ Lc} p.2.m·p.2.w·exInt (j+1) r p.1 p.2.E`, which is `pot j (r+1) recs` by the first
   clause of `extend_sum`, summed over the records.
2. **Per-pool error.** Each pool satisfies `CandBd` (third clause of `extend_sum`, through
   `mem_groupK`), so `herdPool_error` (at cut `j+1`) bounds its error by `(pool mass)/√M`.
3. **Triangle inequality.** `Σ_pools (pool mass)/√M = (Σ_{p ∈ Lc} p.2.m)/√M ≤ mass recs/√M`
   (`sum_groupK`, second clause of `extend_sum`).
4. **Mass and bounds.** `mass (step …) = Σ_pools mass (herdPool pool) = Σ_pools (pool mass)
   ≤ mass recs` (second clause of `herdPool_error`); `RecBd` from the third clause of
   `herdPool_error` (`List.mem_flatMap`).

## Reuse

`CriticalCounting.Walks.HardCore.Sample.sum_groupK`, `…Sample.mem_groupK` (SampleList.lean);
Mathlib `List.sum_le_sum`, `List.mem_flatMap`, `List.map_congr_left`, `abs_add_le`, `add_div`,
`div_le_div_of_nonneg_right`, `Rat.cast_add`, `Real.sqrt_nonneg`. The sum over a `flatMap`
(`step_error_sum_flatMap`) is the 4-line lemma `CriticalCounting.Walks.HardCore.Sample.sum_map_flatMap`
of `SampleGram.lean`, restated here because `SampleGram`'s import closure contains
`CriticalCounting.HardCore.Recursion` (via `SampleRun` → `Moments` → `Cyl` → `Hist` →
`HardCore.History` → `HardCore.Assembly`), whose `IsIndep` clashes with ours (REUSE_AUDIT §5).
-/

namespace CritFPTAS.EngA.N

open CritFPTAS.EngA
open CriticalCounting.Walks.HardCore.Sample (groupK sum_groupK mem_groupK)

/-- The sum of `h` over a `flatMap` is the sum over the outer list of the inner sums
(restatement of `CriticalCounting.Walks.HardCore.Sample.sum_map_flatMap`, SampleGram.lean). -/
private theorem step_error_sum_flatMap {α β M : Type*} [AddCommMonoid M] (L : List α)
    (F : α → List β) (h : β → M) :
    ((L.flatMap F).map h).sum = (L.map fun x => ((F x).map h).sum).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp [List.flatMap_cons, ih]

/-- The triangle inequality over a list, with rational summands cast to `ℝ` and a common
denominator `s`. -/
private theorem step_error_abs_sum_le {α : Type*} (G : List α) (a b m : α → ℚ) (s : ℝ)
    (h : ∀ g ∈ G, |(a g : ℝ) - (b g : ℝ)| ≤ (m g : ℝ) / s) :
    |(((G.map a).sum : ℚ) : ℝ) - (((G.map b).sum : ℚ) : ℝ)| ≤
      (((G.map m).sum : ℚ) : ℝ) / s := by
  induction G with
  | nil => simp
  | cons g G ih =>
    simp only [List.map_cons, List.sum_cons, Rat.cast_add]
    have h1 := h g List.mem_cons_self
    have h2 := ih (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))
    calc |((a g : ℝ) + (((G.map a).sum : ℚ) : ℝ)) - ((b g : ℝ) + (((G.map b).sum : ℚ) : ℝ))|
        = |((a g : ℝ) - (b g : ℝ)) + ((((G.map a).sum : ℚ) : ℝ) - (((G.map b).sum : ℚ) : ℝ))| := by
          congr 1; ring
      _ ≤ |(a g : ℝ) - (b g : ℝ)| + |(((G.map a).sum : ℚ) : ℝ) - (((G.map b).sum : ℚ) : ℝ)| :=
          abs_add_le _ _
      _ ≤ (m g : ℝ) / s + (((G.map m).sum : ℚ) : ℝ) / s := add_le_add h1 h2
      _ = ((m g : ℝ) + (((G.map m).sum : ℚ) : ℝ)) / s := (add_div _ _ _).symm

set_option maxHeartbeats 500000 in
/-- **Node E-STEP (one cut of Theorem 2).** contact.md §5.2, proof steps 2–4: the potential
changes by at most `Σ_u m_u /√M ≤ (mass)/√M`; the mass does not increase. -/
theorem step_error (H_extend_sum : P_extend_sum) (H_herdPool_error : P_herdPool_error) :
    P_step_error := by
  intro U X _ _ I hI hL M j r hM recs hr
  -- the candidates of the records, keyed by their new state
  have hLcBd : ∀ p ∈ recs.flatMap (extend I j), |p.2.w| ≤ 1 ∧ 0 ≤ p.2.m := by
    intro p hp
    obtain ⟨c, hc, hpc⟩ := List.mem_flatMap.1 hp
    exact (H_extend_sum I hI j r c (hr c hc) hL).2.2 p hpc
  -- every pool satisfies `CandBd`
  have hpool : ∀ g ∈ groupK (recs.flatMap (extend I j)), CandBd g.2 := by
    intro g hg c hc
    exact hLcBd (g.1, c) (mem_groupK hg c hc)
  -- `herdPool_error` for every pool (at cut `j + 1`, continuation length `r`)
  have hH : ∀ g ∈ groupK (recs.flatMap (extend I j)),
      |((pot I (j + 1) r (herdPool I M r g.1 g.2) : ℚ) : ℝ) -
          ((g.2.map fun c => c.m * c.w * exInt I (j + 1) r g.1 c.E).sum : ℝ)| ≤
        ((g.2.map Cand.m).sum : ℝ) / Real.sqrt (M : ℝ) ∧
      mass (herdPool I M r g.1 g.2) = (g.2.map Cand.m).sum ∧ RecBd (herdPool I M r g.1 g.2) :=
    fun g hg => H_herdPool_error I hI M (j + 1) r hM g.1 g.2 (hpool g hg)
  have hstep : step I M j r recs =
      (groupK (recs.flatMap (extend I j))).flatMap fun g => herdPool I M r g.1 g.2 := rfl
  -- step 1: the potential of the step, split by pools
  have hpot1 : pot I (j + 1) r (step I M j r recs) =
      ((groupK (recs.flatMap (extend I j))).map fun g =>
        pot I (j + 1) r (herdPool I M r g.1 g.2)).sum := by
    rw [hstep]
    unfold pot
    exact step_error_sum_flatMap _ _ _
  -- step 1: the extended potential, split by pools (`sum_groupK`, then `extend_sum`)
  have hpot2 : pot I j (r + 1) recs =
      ((groupK (recs.flatMap (extend I j))).map fun g =>
        (g.2.map fun c => c.m * c.w * exInt I (j + 1) r g.1 c.E).sum).sum := by
    refine Eq.trans ?_ (sum_groupK (M := ℚ) (recs.flatMap (extend I j))
      (fun a c => c.m * c.w * exInt I (j + 1) r a c.E)).symm
    show pot I j (r + 1) recs =
      ((recs.flatMap (extend I j)).map fun p => p.2.m * p.2.w * exInt I (j + 1) r p.1 p.2.E).sum
    rw [step_error_sum_flatMap]
    unfold pot
    congr 1
    refine List.map_congr_left fun c hc => ?_
    exact ((H_extend_sum I hI j r c (hr c hc) hL).1).symm
  -- step 3: the pool masses add up to at most the mass of the records
  have hmass : ((groupK (recs.flatMap (extend I j))).map fun g => (g.2.map Cand.m).sum).sum ≤
      mass recs := by
    have e := sum_groupK (M := ℚ) (recs.flatMap (extend I j)) (fun _ c => c.m)
    refine (le_of_eq e).trans ?_
    show ((recs.flatMap (extend I j)).map fun p => p.2.m).sum ≤ mass recs
    rw [step_error_sum_flatMap]
    unfold mass
    exact List.sum_le_sum fun c hc => (H_extend_sum I hI j r c (hr c hc) hL).2.1
  refine ⟨?_, ?_, ?_⟩
  · -- the error of the cut
    rw [hpot1, hpot2]
    have hsq : 0 ≤ Real.sqrt (M : ℝ) := Real.sqrt_nonneg _
    have key := step_error_abs_sum_le (groupK (recs.flatMap (extend I j)))
      (fun g => pot I (j + 1) r (herdPool I M r g.1 g.2))
      (fun g => (g.2.map fun c => c.m * c.w * exInt I (j + 1) r g.1 c.E).sum)
      (fun g => (g.2.map Cand.m).sum) (Real.sqrt (M : ℝ)) (by
        intro g hg
        have hp := (hH g hg).1
        exact hp)
    have hm : ((((groupK (recs.flatMap (extend I j))).map fun g =>
        (g.2.map Cand.m).sum).sum : ℚ) : ℝ) ≤ (mass recs : ℝ) := by exact_mod_cast hmass
    exact le_trans key (div_le_div_of_nonneg_right hm hsq)
  · -- the mass does not increase
    have e : mass (step I M j r recs) =
        ((groupK (recs.flatMap (extend I j))).map fun g => (g.2.map Cand.m).sum).sum := by
      rw [hstep]
      unfold mass
      rw [step_error_sum_flatMap]
      congr 1
      exact List.map_congr_left fun g hg => (hH g hg).2.1
    rw [e]
    exact hmass
  · -- the records keep their bounds
    intro c hc
    rw [hstep] at hc
    obtain ⟨g, hg, hcg⟩ := List.mem_flatMap.1 hc
    exact (hH g hg).2.2 c hcg

/-- The frozen statement `CritFPTAS.EngA.step_error` (`EngANodes.lean`), restated verbatim with
the two assumed frozen nodes `extend_sum` and `herdPool_error` as explicit hypotheses. -/
theorem step_error_proof (H_extend_sum : P_extend_sum) (H_herdPool_error : P_herdPool_error)
    {U X : Type} [DecidableEq U] [DecidableEq X]
    (I : Inst U X) (hI : WtBd I) (hL : 0 < I.L) (M j r : ℕ) (hM : 1 ≤ M)
    (recs : List (Rec U X)) (hr : RecBd recs) :
    |((pot I (j + 1) r (step I M j r recs) : ℚ) : ℝ) - (pot I j (r + 1) recs : ℝ)| ≤
      (mass recs : ℝ) / Real.sqrt (M : ℝ) ∧
    mass (step I M j r recs) ≤ mass recs ∧ RecBd (step I M j r recs) :=
  step_error H_extend_sum H_herdPool_error I hI hL M j r hM recs hr

end CritFPTAS.EngA.N
