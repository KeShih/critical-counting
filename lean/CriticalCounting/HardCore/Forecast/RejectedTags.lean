import CriticalCounting.HardCore.Forecast.NominalProfile

/-!
# The last coarse discard in Appendix E

A retained coarse tag is not reweighted. Each discarded tag is charged
only on globally live, previously passing draws. This pays its small joint
event by the tag weight times the probability threshold. The remainder
is an explicit exceptional probability on the original nominal seed law.

Integration notes (review). Status: sound, exact bookkeeping, read-only review. retainTicket E rejects a whole coarse tag (E c ≡ False, BranchMixed.false_tag) when NominalProfile.liveTicket fails under the old passing law. Otherwise it keeps E c. retained_ticket: on every positive tag of retainTicket E the passing law is literally unchanged and the liveTicket holds under it. Together with liveTicket.score this supplies Certificate.witness on every retained positive tag, and hence the witness behind Scored.bad_mass's τ = e^{-v}. It also supplies the ticket hypothesis of nominal_intensity, so hX holds on retained tags given the remaining Certificate fields. That composition is not written. discard_ticket (PortInj, 1 ≤ d, Good root) proves discard(retainTicket E) ≤ discard(E) + nominalHigh + e^{-b} on the original nominal seed law. The e^{-b} term is the live, E-passing, light mass of all rejected tags. It is bounded through screen_product and the pushforward identity, with no division by pass masses and no tag-cardinality factor. This closes the 'low joint event' discard of step 13 (ScoredRoots scope (iii) and the corresponding Allocation item in BranchMixed) up to nominalHigh. nominalHigh is NOT bounded; it is an explicit term in the conclusion, not a hypothesis. It equals Pr_nominal(live ∧ Σ_j charge_w(A_j) > a) and carries the paper's claim that 'valid paths failing the score bound were negligible on the original law'. For Allocation's cost one needs nominalHigh ≲ e^{-2L}/M² at polylogarithmic a. That needs three unformalised steps: the deterministic bound Σ_j charge_w(A_j) ≤ Σ_turns charge_w(N[pivot]) on live histories; the bare-run form of Walk.ScoreExp's tail on the nominal seed law; and ScoreMoment's first moment with w = Bsc_k/M. Also open: the endpoint-transition and low-pass discards; the single-word screens behind Certificate.word; the anchor budget (Certificate.fixed); and the sum of all of these into discard_r. (w, a, b) are global, so the retained-tag Certificates must use the same w, a, b. No Allocation, ForecastTheorem, (U14) or cost model. README needs an E row. Review finding (major, scope): `nominalHigh` = Pr_nominal(live ∧ total cell score > a) is not bounded anywhere in the repository; it is the paper's "valid paths failing the score bound were negligible on the original law". Without a bound (≲ e^{-2L}/M² at polylogarithmic a), BranchMixed's discard budget is not met, so this step-13 discard is closed only up to that unestimated term.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-nominal-profile, file RejectedTags.lean (sha256 e8f93204...); rechecked here.

Update (integration, 2026-12-13): `nominalHigh` is now bounded: `NominalPayment.nominalHigh_le` gives nominalHigh ≤ 2e^{−τa} for every Good root, time, level and a, under PortInj, 2 ≤ d, w ≥ 0, τ ≥ 0 and the Green-form clock 4τ·Σ_y G(x,y)·charge_w(N[y]) ≤ 1, which `SlotCapacity.clock_of_score` proves unconditionally for w = Bsc_k/M_w, 2^k ≥ 8 log(2n), τ = M_w/(4·clockC·log(2n)^4); that composite corollary is not written. `discard_ticket_paid` gives discard(retainTicket E) ≤ discard(E) + 2e^{−τa} + e^{−b}; discard(E) itself (the single-word screens) remains open.
-/

noncomputable section
namespace CriticalCounting.ForecastSwap.LiftedPulse

open Finset ForecastLayers ForecastLayers.Dyadic Chronology Branch
open Branch.Physical Seeds Integration Fourier
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {d : ℕ}
  (P : PortNumbering G d) (s : HState V d) (t : ℕ)
  (r : Fin (PortNumbering.padExp t)) (E : Extra P s t r)
  (w : V → ℝ) (a b : ℝ)

/-- Entire tag rejection, never conditioning on a binary test. -/
def retainTicket : Extra P s t r :=
  fun c => if liveTicket P s t r c E w a b then E c else fun _ _ => False

omit [DecidableRel G.Adj] in
/-- A positive retained tag has exactly its original product law and a
valid lower-mass ticket *under that product*. -/
theorem retained_ticket (c : Coarse P s t r)
    (hc : positive P s t r (retainTicket P s t r E w a b) c) :
    passing P s t r (retainTicket P s t r E w a b) c = passing P s t r E c ∧
      liveTicket P s t r c (retainTicket P s t r E w a b) w a b := by
  have hk : liveTicket P s t r c E w a b := by
    by_contra h
    exact false_tag P s t r (retainTicket P s t r E w a b) c
      (fun _ _ => by simp [retainTicket, h]) hc
  have he : passing P s t r (retainTicket P s t r E w a b) c = passing P s t r E c := by
    have ht : retainTicket P s t r E w a b c = E c := by
      unfold retainTicket
      exact if_pos hk
    unfold passing passTest
    rw [ht]
  refine ⟨he, ?_⟩
  unfold liveTicket
  rw [he]
  exact hk

private def refused (c : Coarse P s t r) (z : Words P s t r) : ℝ :=
  if ¬ liveTicket P s t r c E w a b ∧ (∀ j, passTest P s t r E c j (z j)) ∧
    liveLight P s t r c w a z then 1 else 0

omit [DecidableRel G.Adj] in
/-- This is a fibre integral under the RAW interior seed law. Zero pass
masses are harmless; no division by an individual tag weight is used. -/
private lemma refused_fibre (c : Coarse P s t r) :
    pexp (rawBlocks P s t r) (refused P s t r E w a b c) ≤ Real.exp (-b) := by
  have hμ : ∀ j u, 0 ≤ rawBlocks P s t r j u :=
    blockLaw_nonneg (positions r) (μ := P.nomSeedLaw (rootDart s) t)
      (fun i z => (seedLaw_pos _ _ i z).le)
  have h1 : ∀ j, ∑ u, rawBlocks P s t r j u = 1 :=
    sum_blockLaw (positions r) (μ := P.nomSeedLaw (rootDart s) t) (fun i => sum_seedLaw _ _ i)
  by_cases hk : liveTicket P s t r c E w a b
  · simpa [pexp, refused, hk] using (Real.exp_pos (-b)).le
  unfold liveTicket at hk
  refine le_trans ?_ (le_of_not_ge hk)
  unfold pexp
  refine sum_le_sum fun z _ => ?_
  have hz := pmass_nonneg (screenLaw_nonneg (passTest P s t r E c) hμ) z
  change _ ≤ pmass (screenLaw (rawBlocks P s t r) (passTest P s t r E c)) z *
    (if liveLight P s t r c w a z then 1 else 0)
  unfold refused
  split
  · rename_i he
    rw [if_pos he.2.2, mul_one, mul_one,
      screen_product (passTest P s t r E c) hμ z he.2.1]
    exact mul_le_of_le_one_left hz (screen_probability (passTest P s t r E c) hμ h1).2
  · rw [mul_zero]
    exact mul_nonneg hz (by split <;> norm_num)

omit [DecidableRel G.Adj] in
/-- No cardinality of the coarse alphabet occurs in the rejection tax. -/
private lemma refused_mass :
    (∑ σ : P.Sd s t, P.wS s t σ * refused P s t r E w a b
      (tag (positions r) σ) (groups (positions r) σ)) ≤ Real.exp (-b) := by
  let μ := P.nomSeedLaw (rootDart s) t
  have hμ : ∀ i z, 0 ≤ μ i z := fun i z => (seedLaw_pos _ _ i z).le
  have h1 : ∀ i, ∑ z, μ i z = 1 := fun i => sum_seedLaw _ _ i
  let F := refused P s t r E w a b
  calc
    _ ≤ ∑ c, tagWeight (positions r) μ c * Real.exp (-b) := by
      rw [← sum_fiberwise univ (tag (positions r) (Ω := NomAlph P s t))]
      refine sum_le_sum fun c _ => ?_
      calc
        _ = ∑ σ ∈ univ.filter (fun σ => tag (positions r) σ = c),
            pmass μ σ * F c (groups (positions r) σ) := by
          refine sum_congr rfl fun σ hσ => ?_
          have he : tag (positions r) σ = c := (mem_filter.mp hσ).2
          exact congrArg (fun b => pmass μ σ * F b (groups (positions r) σ)) he
        _ = _ := pushforward (positions r) μ c (F c)
        _ ≤ _ := mul_le_mul_of_nonneg_left (refused_fibre P s t r E w a b c)
          (tagWeight_nonneg (positions r) hμ c)
    _ = _ := by rw [← sum_mul, sum_tagWeight (positions r) h1, one_mul]

/-- The external term is the original-law live score excess, NOT an
estimate under joint conditioning or the independently passing law. -/
def nominalHigh : ℝ :=
  ∑ σ : P.Sd s t, P.wS s t σ *
    (if P.liveS s t σ = true ∧ a < ProductChord.total
        (Scored.cellScore P s t r (tag (positions r) σ) w) (groups (positions r) σ)
      then 1 else 0)

theorem discard_ticket (hinj : P.PortInj) (hd : 1 ≤ d) (hs : P.Good s) :
    discard P s t r (retainTicket P s t r E w a b) ≤
      discard P s t r E + nominalHigh P s t r w a + Real.exp (-b) := by
  refine le_trans ?_ (add_le_add le_rfl (refused_mass P s t r E w a b))
  unfold Branch.discard nominalHigh
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun σ _ => ?_
  have hw : 0 ≤ P.wS s t σ :=
    pmass_nonneg (μ := P.nomSeedLaw (rootDart s) t) (fun i z => (seedLaw_pos _ _ i z).le) σ
  rw [← mul_add, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ hw
  let c := tag (positions r) σ
  let x := groups (positions r) σ
  have hpos : 0 ≤ refused P s t r E w a b c x := by unfold refused; split <;> norm_num
  split
  · rename_i hold
    by_cases hp : passes P s t r E σ
    · have hk : ¬ liveTicket P s t r c E w a b := by
        intro he
        apply hold.2
        intro j
        change retainTicket P s t r E w a b c j (x j)
        rw [retainTicket,if_pos he]
        exact hp j
      by_cases ha : ProductChord.total (Scored.cellScore P s t r c w) x ≤ a
      · have hl : P.liveS s t (draw P s t r (rep P s t r c) x) = true := by
          simpa only [c,x,draw_rep] using hold.1
        have hu : ∀ j, passTest P s t r E c j (x j) :=
          screens_of_holds P s t r (rep P s t r c) _ x
            ((selector_with_start P s t r (rep P s t r c) (E c) hinj hd hs x).mpr ⟨hp,hl⟩)
        have hr : refused P s t r E w a b c x = 1 := if_pos ⟨hk,hu,hl,ha⟩
        exact le_add_of_nonneg_of_le (add_nonneg (by split <;> norm_num)
          (by split <;> norm_num)) hr.ge
      · have he := lt_of_not_ge ha
        exact le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (by split <;> norm_num)
          (le_of_eq (if_pos ⟨hold.1,he⟩).symm)) hpos
    · rw [if_pos ⟨hold.1,hp⟩]
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by split <;> norm_num)) hpos
  · exact add_nonneg (add_nonneg (by split <;> norm_num) (by split <;> norm_num)) hpos

end CriticalCounting.ForecastSwap.LiftedPulse
