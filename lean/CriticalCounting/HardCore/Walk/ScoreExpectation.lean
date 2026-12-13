import CriticalCounting.HardCore.Walk.ScoreStopped

/-!
# Stopped additive expectations on the bare simple path run

With a fixed initial history, the stopped expectation of the sum of
a vertex observable is exactly the sum of its live one-time expectations.
The latter is dominated, for nonnegative observables, by the unconditioned
simple-path Green kernel. This proves both run-form claims from their
respective Green estimates, with no enlargement of the constants.

Integration notes (review). Scope: Appendix C.2, the run (stopped-law) forms of the additive score claim and of the expected closed-neighbourhood B-sum. `runExp_score_eq_runSum` is an exact identity between the stopped-law expectation of the word score and E Σ_{t<b∗} f(X_t), valid for signed f from any live history. `runSum_le_green` gives E Σ_{t<b∗} f(X_t) ≤ Σ_z G(x,z)f(z) for f ≥ 0 and any live history x::p, with no (d+1)/d factor. `additiveScoreClaim_of_heat` proves the literal `Geometry.AdditiveScoreClaim d` with C = cycleCoef d H. Its only hypotheses are d ≥ 2, H ≥ 0 and the uniform pointwise bound greenJ ≤ H/(r+1)² on all graphs of maximum degree ≤ d+1. `BSumClaim_of_green` proves the literal `Geometry.BSumClaim d` with Cj = 8 and C = momentCoef d H K, adding the uniform row bubble Σ_w G(x,w)² ≤ K log(2n). Both uniform premises are conjuncts of `Visits.G1_unconditional`, so AdditiveScoreClaim d and BSumClaim d hold unconditionally for every d ≥ 2 (composed in `Walk.bare_score_claims`). Statements note (1) said that run form ⇒ Green form is not formalized. That direction is still not formalized, but it is no longer needed: the Green form is proved directly (`CycleCode.additiveScore_of_heat`), and this file proves Green ⇒ run. Not covered: the vertex-sum B-sum (immediate from B ≥ 0, not stated), the deterministic half of (G2), (G4) and (G5). Duplication: `runW_le` repeats the induction inside `ScoreStopped.stopped_weight_le`, and the stem injection repeats `ScoreStopped.runProb_bsum_le`. No cost model is involved.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-score-expectation (sha256 9dc85b44...; lint fixes: three omit lines, one unused simp argument); rechecked here.
-/

noncomputable section

open Finset
open scoped Classical

namespace CriticalCounting.HardCore.Walk.ScoreExpectation

open ScoreMoment ScoreStopped

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d t : ℕ} {x : V} {p q l : List V}

/-- The part of the accumulated score *before* the current vertex.
The earlier history, apart from its initial tip, never contributes. -/
private def spent (f : V → ℝ) (q l : List V) : ℝ :=
  ((l.tail.take (l.length - q.length)).map f).sum

omit [Fintype V] [DecidableEq V] in
private lemma score_eq (f : V → ℝ) (q l : List V) :
    ScoreExp.score f (Geometry.word q l).reverse =
      (l.head?.map f).getD 0 + spent f q l := by
  cases l <;> simp [ScoreExp.score, Geometry.word, spent]

omit [Fintype V] [DecidableEq V] in
private lemma spent_cons (f : V → ℝ) (hlen : q.length ≤ l.length) (z : V) :
    spent f q (z :: l) = ScoreExp.score f (Geometry.word q l).reverse := by
  simp only [spent, List.tail_cons, List.length_cons, Geometry.word, List.reverse_reverse,
    ScoreExp.score, show l.length + 1 - q.length = l.length - q.length + 1 by omega]

/-- Discrete stopped occupation identity. It holds even for signed f;
no degree restriction or positivity assumption enters this telescoping. -/
theorem runExp_score_eq_runSum (hq : q ∈ Geometry.SP G) (f : V → ℝ) :
    Geometry.runExp G d q (fun l => ScoreExp.score f (Geometry.word q l).reverse) =
      Geometry.runSum G d q f := by
  let S (t : ℕ) := ∑ l ∈ ext G t q, Geometry.runW d q l * spent f q l
  have hs (t : ℕ) : S (t + 1) =
      ∑ l ∈ ext G t q, Geometry.runW d q l * ((step G l).card / Geometry.slots d l) *
        ScoreExp.score f (Geometry.word q l).reverse := by
    unfold S
    rw [ext_succ, sum_biUnion (step_pairwiseDisjoint _)]
    refine sum_congr rfl fun l hl => ?_
    have hlen := Geometry.length_le_of_mem_ext hl
    calc
      _ = ∑ _l' ∈ step G l, Geometry.runW d q l * (Geometry.slots d l)⁻¹ *
          ScoreExp.score f (Geometry.word q l).reverse := by
            refine sum_congr rfl fun l' hl' => ?_
            obtain ⟨-, -, v, -, -, -, rfl⟩ := mem_step.1 hl'
            rw [Geometry.runW_cons hlen, spent_cons f hlen]
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
  have hm (t : ℕ) : ∑ l ∈ ext G t q,
      Geometry.stopW G d q l * ScoreExp.score f (Geometry.word q l).reverse =
      (∑ l ∈ ext G t q, Geometry.runW d q l * (l.head?.map f).getD 0) +
        (S t - S (t+1)) := by
    rw [hs t]
    unfold S
    rw [← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    rw [Geometry.stopW, score_eq]
    ring
  have h0 : S 0 = 0 := by simp [S, ext_zero, spent]
  have hn : S (Fintype.card V) = 0 := by
    refine sum_eq_zero fun l hl => ?_
    obtain ⟨hne,hn,hc⟩ := Geometry.mem_SP.1 hq
    obtain ⟨hlength,-,hnd,-⟩ := (mem_ext hne hn hc).1 hl
    have := hnd.length_le_card
    have := List.length_pos_of_ne_nil hne
    omega
  unfold Geometry.runExp Geometry.runSum
  rw [sum_congr rfl fun t _ => hm t, sum_add_distrib, sum_range_sub' S, h0, hn]
  ring

/-- A live extension has no more mass than its ambient simple path. -/
theorem runW_le (hd : 1 ≤ d) (hl : l ∈ ext G t q) :
    Geometry.runW d q l ≤ ((d:ℝ)^t)⁻¹ := by
  have hlen : l.length - q.length = t := by have := length_of_mem_ext hl; omega
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  rw [Geometry.runW, hlen]
  calc
    _ ≤ ∏ _i ∈ range t, (d:ℝ)⁻¹ := by
      refine prod_le_prod (fun i _ => (inv_pos.2 (Geometry.slots_pos hd _)).le) ?_
      intro i _
      apply inv_anti₀ hd0
      unfold Geometry.slots
      split_ifs <;> linarith
    _ = _ := by simp

omit [Fintype V] [DecidableEq V] in
private lemma tip_nonneg (f : V → ℝ) (hf : ∀ z, 0 ≤ f z) (l : List V) :
    0 ≤ (l.head?.map f).getD 0 := by
  cases l with
  | nil => exact le_rfl
  | cons z _ => exact hf z

private lemma green_at_head (d : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) (x : V) (f : V → ℝ) :
    ∑ z, greenJ G d t x z * f z =
      ∑ l ∈ spaths G t x, ((d:ℝ)^t)⁻¹ * (l.head?.map f).getD 0 := by
  simp only [greenJ, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun r hr => ?_
  obtain ⟨z,l,rfl⟩ := List.exists_cons_of_ne_nil
    (ne_nil_of_mem_ext (G := G) (List.cons_ne_nil x []) hr)
  simp [ite_mul]

/-- Pointwise Green domination for the run from an arbitrary predecessor
history. The same stem map as for the probability bound handles t=0. -/
theorem runSum_le_green (hd : 1 ≤ d) (hq : x :: p ∈ Geometry.SP G)
    (f : V → ℝ) (hf : ∀ z, 0 ≤ f z) :
    Geometry.runSum G d (x :: p) f ≤ ∑ z, green G d x z * f z := by
  have hg : ∑ z, green G d x z * f z =
      ∑ t ∈ range (Fintype.card V), ∑ z, greenJ G d t x z * f z := by
    simp only [green, sum_mul]
    rw [sum_comm]
  unfold Geometry.runSum
  rw [hg]
  refine sum_le_sum fun t _ => ?_
  rw [green_at_head]
  refine Geometry.sum_le_sum_of_injOn' (fun l => (Geometry.word (x :: p) l).reverse)
    ?_ (fun _ hl => (stem_of_ext hq hl).1) ?_ ?_
  · intro a ha b hb he
    exact (stem_of_ext hq ha).2.symm.trans
      ((congrArg (fun w : List V => w ++ p) he).trans (stem_of_ext hq hb).2)
  · intro l hl
    have he : (Geometry.word (x :: p) l).reverse.head? = l.head? := by
      cases l <;> simp [Geometry.word]
    rw [he]
    exact mul_le_mul_of_nonneg_right (runW_le hd hl) (tip_nonneg f hf l)
  · intro r _
    exact mul_nonneg (by positivity) (tip_nonneg f hf r)

/-- Only the heat estimate is needed for the additive score. -/
theorem additiveScoreClaim_of_heat (hd : 2 ≤ d) {H : ℝ} (hH : 0 ≤ H)
    (hheat : ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W)
        [DecidableRel G.Adj], (∀ v, G.degree v ≤ d+1) →
      ∀ r u v, greenJ G d r u v ≤ H / ((r:ℝ)+1)^2) :
    Geometry.AdditiveScoreClaim d := by
  refine ⟨cycleCoef d H, ?_⟩
  intro W _ _ G _ hdeg q hq j
  obtain ⟨x,p,rfl⟩ := List.exists_cons_of_ne_nil (Geometry.mem_SP.1 hq).1
  exact (runSum_le_green (by omega : 1 ≤ d) hq (Geometry.cj G d j) (Geometry.cj_nonneg j)).trans
    (CycleCode.additiveScore_of_heat hd hdeg hH (hheat W G hdeg) j x)

/-- The exact first-moment claim of Appendix C.2, with the same threshold
as the stopped tail and no loss from converting final words to live sums. -/
theorem BSumClaim_of_green (hd : 2 ≤ d) {H K : ℝ} (hH : 0 ≤ H)
    (hG₁ : ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W)
        [DecidableRel G.Adj], (∀ v, G.degree v ≤ d+1) →
      (∀ r u v, greenJ G d r u v ≤ H / ((r:ℝ)+1)^2) ∧
      (∀ x, ∑ w, green G d x w ^ 2 ≤ K * Real.log (2 * Fintype.card W))) :
    Geometry.BSumClaim d := by
  refine ⟨8, momentCoef d H K, by norm_num, ?_⟩
  intro W _ _ G _ hdeg k₀ hk₀ q hq
  obtain ⟨x,p,rfl⟩ := List.exists_cons_of_ne_nil (Geometry.mem_SP.1 hq).1
  obtain ⟨heat,hB⟩ := hG₁ W G hdeg
  let w := fun v => Geometry.bD G d k₀ (Geometry.nbhd G v)
  have hw : ∀ v, 0 ≤ w v := fun _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  simp only [bsum_eq_score]
  rw [runExp_score_eq_runSum hq]
  exact (runSum_le_green (by omega : 1 ≤ d) hq w hw).trans
    (neighborhood_moment hd hdeg hH heat hB hk₀ x)

end CriticalCounting.HardCore.Walk.ScoreExpectation
