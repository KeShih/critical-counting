import CriticalCounting.HardCore.Walk.ScoreMoment
import CriticalCounting.HardCore.Walk.ScoreExp
import CriticalCounting.HardCore.Geometry.Statements

/-!
# From the Green score to the actual stopped-law probability in (G2)

The start q₀ is an arbitrary nonempty simple live history. Each t-step
extension has a unique active stem of t+1 vertices, including the initial
head. Keeping only this stem is injective for fixed history. Its stopped
weight is at most d^{-t}, including loose starts and deficient degrees.
We use the ambient simple-prefix bound, so no conditioning on survival
or on a prescribed endpoint occurs.

Integration notes (review). Scope: Appendix C.2, the probability half of (G2). `G2TailClaim_of_green` proves the literal `Geometry.G2TailClaim d` with Cj = 8 and C = 4·momentCoef(d,H,K). It assumes d ≥ 2, H ≥ 0, and, uniformly over all finite simple graphs of maximum degree ≤ d+1 with H and K fixed before the graph, the pointwise bound greenJ ≤ H/(r+1)² and the row bubble Σ_w G(x,w)² ≤ K log(2n). The threshold is 4·momentCoef·A·L·log⁴(2n), with one constant chosen before A. This is the C·A·L strengthening recorded in note (3) of `Geometry/Statements.lean`; the paper's C_A form follows by `G2TailClaim.toPaper`. Both uniform premises are the second and third conjuncts of `Visits.G1_unconditional`. So G2TailClaim d, and hence G2TailClaimPaper d, hold unconditionally for every d ≥ 2 (composed in `Walk.bare_score_claims` and `Walk.bare_score_paper_tail`). This closes the open item in the notes of `Walk/ScoreExp.lean` that the passage from ambient d^{-j} prefix mass to the bare-run law was not formalized (`stem_of_ext`, `stopped_weight_le`, `runProb_bsum_le`). The proof is not the paper's restart argument: it uses the exponential potential of `ScoreExp.tail_le` at τ = 1/(2U), with U the Green first moment from `ScoreMoment.neighborhood_moment`. Not covered: the deterministic half of (G2) (`Geometry.G2_det`); a joint statement with one k₀ satisfying both 2^{k₀} ≥ 8 log(2n) (here) and 2^{k₀} ≤ Cj' log(2n) (G2_det; the least admissible k₀ gives Cj' = 16 and k₀ ≥ 3); (G4) and (G5). Duplication: the runW ≤ d^{-t} induction inside `stopped_weight_le` is proved again as `ScoreExpectation.runW_le`, and the stem-injection argument is repeated in `ScoreExpectation.runSum_le_green`. No cost model is involved.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-additive-suite/Stopped/fix1 (sha256 59bef77a...); rechecked here.
-/

noncomputable section

open Finset
open scoped Classical

namespace CriticalCounting.HardCore.Walk.ScoreStopped

open ScoreMoment

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d t : ℕ} {x : V} {p l : List V}

/-- The stored stem starts at x, with t+1 vertices; appending the
fixed earlier history p recovers the full terminal extension. -/
theorem stem_of_ext (hq : x :: p ∈ Geometry.SP G) (hl : l ∈ ext G t (x :: p)) :
    (Geometry.word (x :: p) l).reverse ∈ spaths G t x ∧
      (Geometry.word (x :: p) l).reverse ++ p = l := by
  obtain ⟨hne,hn,hc⟩ := Geometry.mem_SP.1 hq
  obtain ⟨hlen,⟨a,rfl⟩,hnd,hch⟩ := (mem_ext hne hn hc).1 hl
  have ha : a.length = t := by
    rw [List.length_append] at hlen
    omega
  have hw : (Geometry.word (x :: p) (a ++ x :: p)).reverse = a ++ [x] := by
    rw [Geometry.word, List.reverse_reverse, hlen, Nat.add_sub_cancel, ← ha,
      List.take_append, List.take_of_length_le (by omega),
      show a.length+1-a.length = 1 by omega]
    rfl
  rw [hw]
  have hpre : a ++ [x] <+: a ++ x :: p := ⟨p, by simp⟩
  exact ⟨mem_spaths.2 ⟨by simp [ha], List.suffix_append _ _, hnd.sublist hpre.sublist,
    (List.isChain_split.1 hch).1⟩, by simp⟩

/-- No slot map is needed: ext is already a set of stored paths, and
every extension factor is 1/d or 1/(d+1). -/
theorem stopped_weight_le (hd : 1 ≤ d) {q : List V} (hl : l ∈ ext G t q) :
    Geometry.stopW G d q l ≤ ((d:ℝ)^t)⁻¹ := by
  have hrun : Geometry.runW d q l ≤ ((d:ℝ)^t)⁻¹ := by
    induction t generalizing l with
    | zero =>
      rw [ext_zero, mem_singleton] at hl
      subst l
      simp [Geometry.runW_self]
    | succ t ih =>
      rw [ext_succ, mem_biUnion] at hl
      obtain ⟨v,hv,hl⟩ := hl
      obtain ⟨-, -, u, -, -, -, rfl⟩ := mem_step.1 hl
      have hd0 : (0:ℝ) < d := by exact_mod_cast hd
      have hs : (d:ℝ) ≤ Geometry.slots d v := by
        unfold Geometry.slots
        split_ifs <;> linarith
      rw [Geometry.runW_cons (Geometry.length_le_of_mem_ext hv), pow_succ, mul_inv]
      exact mul_le_mul (ih hv) (inv_anti₀ hd0 hs)
        (inv_pos.2 (Geometry.slots_pos hd v)).le (by positivity)
  rw [Geometry.stopW]
  exact le_trans (mul_le_of_le_one_right (Geometry.runW_nonneg hd q l)
    (sub_le_self _ (div_nonneg (Nat.cast_nonneg _) (Geometry.slots_pos hd l).le))) hrun

/-- ScoreExp uses the reversed (head-first) list, Geometry.bsum the
chronological one. These give exactly the same sum, including the start. -/
theorem bsum_eq_score (k₀ : ℕ) (w : List V) :
    Geometry.bsum G d k₀ w =
      ScoreExp.score (fun v => Geometry.bD G d k₀ (Geometry.nbhd G v)) w.reverse := by
  simp [Geometry.bsum, Geometry.bD, ScoreExp.score]

/-- The actual stopped event is dominated by an ambient simple-prefix
sum, without an extra factor n, d or a degree lower bound. -/
theorem runProb_bsum_le (hd : 1 ≤ d) (hq : x :: p ∈ Geometry.SP G) (k₀ : ℕ) (s : ℝ) :
    Geometry.runProb G d (x :: p)
      (fun l => s < Geometry.bsum G d k₀ (Geometry.word (x :: p) l)) ≤
      ∑ t ∈ range (Fintype.card V), ∑ r ∈ spaths G t x,
        if s ≤ ScoreExp.score (fun v => Geometry.bD G d k₀ (Geometry.nbhd G v)) r
        then ((d:ℝ)^t)⁻¹ else 0 := by
  unfold Geometry.runProb
  refine sum_le_sum fun t _ => ?_
  refine Geometry.sum_le_sum_of_injOn' (fun l => (Geometry.word (x :: p) l).reverse)
    ?_ (fun _ hl => (stem_of_ext hq hl).1) ?_ ?_
  · intro a ha b hb he
    exact (stem_of_ext hq ha).2.symm.trans
      ((congrArg (fun w : List V => w ++ p) he).trans (stem_of_ext hq hb).2)
  · intro l hl
    simp only [bsum_eq_score]
    split_ifs with hs ht
    · exact stopped_weight_le hd hl
    · exact (ht hs.le).elim
    · positivity
    · exact le_rfl
  · intro r _
    split_ifs <;> positivity

private lemma prefactor_le (hd : 2 ≤ d) (n : ℕ) {A L : ℝ}
    (hA : 1 ≤ A) (hL : 2 + Real.log (n + 2) ≤ L) :
    2 * (n:ℝ) * (((d:ℝ)+1)/d) ≤ Real.exp (A*L) := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) < d := by linarith
  have hk : ((d:ℝ)+1)/d ≤ 3/2 := by rw [div_le_iff₀ hd0]; linarith
  have hlog : 0 ≤ Real.log (n+2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hL0 : 0 ≤ L := by linarith
  have he : (3:ℝ) ≤ Real.exp 2 := by linarith only [Real.add_one_le_exp (2:ℝ)]
  calc
    _ ≤ 2 * (n:ℝ) * (3/2) := mul_le_mul_of_nonneg_left hk (by positivity)
    _ ≤ 3 * ((n:ℝ)+2) := by linarith
    _ ≤ Real.exp 2 * ((n:ℝ)+2) := mul_le_mul_of_nonneg_right he (by positivity)
    _ = Real.exp (2 + Real.log (n+2)) := by
      rw [Real.exp_add, Real.exp_log (by positivity)]
    _ ≤ Real.exp (A*L) := Real.exp_le_exp.mpr
      (hL.trans (le_mul_of_one_le_left hL0 hA))

/-- Per graph, every live history; K is the coefficient of the row
bubble, and H the coefficient of the pointwise heat profile. -/
theorem runProb_tail (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d+1) {H K : ℝ}
    (hH : 0 ≤ H) (heat : ∀ r u v, greenJ G d r u v ≤ H / ((r:ℝ)+1)^2)
    (hB : ∀ x, ∑ w, green G d x w ^ 2 ≤ K * Real.log (2 * Fintype.card V))
    {k₀ : ℕ} (hk₀ : 8 * Real.log (2 * Fintype.card V) ≤ (2:ℝ)^k₀)
    {A L : ℝ} (hA : 1 ≤ A) (hL : 2 + Real.log (Fintype.card V + 2) ≤ L)
    {q : List V} (hq : q ∈ Geometry.SP G) :
    Geometry.runProb G d q (fun l =>
      4 * momentCoef d H K * A * L * Real.log (2 * Fintype.card V)^4 <
        Geometry.bsum G d k₀ (Geometry.word q l)) ≤ Real.exp (-(A*L)) := by
  obtain ⟨x,p,rfl⟩ := List.exists_cons_of_ne_nil (Geometry.mem_SP.1 hq).1
  let n := Fintype.card V
  let w := fun v => Geometry.bD G d k₀ (Geometry.nbhd G v)
  let U := momentCoef d H K * Real.log (2 * n)^4
  let s := 4 * momentCoef d H K * A * L * Real.log (2 * n)^4
  let τ := (1:ℝ) / (2 * U)
  have hn : 1 ≤ n := Fintype.card_pos_iff.2 ⟨x⟩
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 < Real.log (2 * n) := Real.log_pos (by linarith)
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) < d := by linarith
  have hden : 0 < (d:ℝ)-1 := by linarith
  have hU : 0 < U := by unfold U momentCoef cycleCoef; positivity
  have hτ : 0 ≤ τ := by unfold τ; positivity
  have hsmall : τ * U ≤ 1/2 := by
    unfold τ
    apply le_of_eq
    field_simp
  have hts : τ * s = 2 * (A*L) := by
    have he : s = 2 * U * (2 * (A*L)) := by unfold s U; ring
    rw [he]
    unfold τ
    field_simp
  have hw : ∀ v, 0 ≤ w v := fun _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have hh : ∀ y, (∑ z, green G d y z * w z) ≤ U :=
    neighborhood_moment hd hdeg hH heat hB hk₀
  have hd₁ : 1 ≤ d := by omega
  refine (runProb_bsum_le hd₁ hq k₀ s).trans ?_
  refine (ScoreExp.tail_le G d hd₁ hdeg hw hτ hh hsmall x s).trans ?_
  rw [hts]
  refine (mul_le_mul_of_nonneg_right (prefactor_le hd n hA hL)
    (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

/-- Uniform G1 input on arbitrary finite simple graphs. Both constants
are chosen *before* the graph, as needed by the owner's claim. -/
theorem G2TailClaim_of_green (hd : 2 ≤ d) {H K : ℝ} (hH : 0 ≤ H)
    (hG₁ : ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W)
        [DecidableRel G.Adj], (∀ v, G.degree v ≤ d+1) →
      (∀ r u v, greenJ G d r u v ≤ H / ((r:ℝ)+1)^2) ∧
      (∀ x, ∑ w, green G d x w ^ 2 ≤ K * Real.log (2 * Fintype.card W))) :
    Geometry.G2TailClaim d := by
  refine ⟨8, 4 * momentCoef d H K, by norm_num, ?_⟩
  intro W _ _ G _ hdeg k₀ hk₀ A L hA hL q hq
  obtain ⟨heat,hB⟩ := hG₁ W G hdeg
  exact runProb_tail hd hdeg hH heat hB hk₀ hA hL hq

end CriticalCounting.HardCore.Walk.ScoreStopped
