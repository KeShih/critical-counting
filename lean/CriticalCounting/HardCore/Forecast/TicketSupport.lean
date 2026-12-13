import CriticalCounting.HardCore.Forecast.RejectedTags

/-!
# Scored roots from a real retained nominal tag

All support statements are relative to an independent unary-passing
law. A joint live-and-light event is used only for existence of one
witness, not to change that law. Its emissions contain the anchors
modulo the original root omissions by exact chronological replay.

Integration notes (review). Status: sound, read-only review, exact bookkeeping with no conditioning on the joint event.
unitCells E w adds the per-word unary screen cellScore_c(w) ≤ 1. discard_unitCells (w ≥ 0) gives discard(unitCells E w) ≤ discard(E) + nominalHigh(w,1): one total-score term, no cell count.
baseline_cover (PortInj, 1 ≤ d, Good s): on one joint live draw of rep c, baseline(c) ⊆ (univ\s.S) ∪ ⋃_j wordsAt_j, via Chronology.reconstructed and replay. liveTicket.baseline turns the ticket, used only for the existence of one live-light witness, into charge_w(baseline) ≤ charge_w(univ\s.S) + a. This is the paper's 'it bounds the anchor score'.
scoredFromTicket and retained_scored construct an actual Scored.Certificate on every positive tag of retainTicket(unitCells E w) w a b, with A.(w,a,b) = (w,a,b), initial = charge_w(univ\s.S) + a and terminal = z. word comes from the unit screen (supported_extra), fixed from the ticket and replay, and witness from liveTicket.score. The ticket is also returned at the same (A.w, A.a, A.b).
Closes on retained positive tags:
- the open Certificate fields word, fixed and witness/ticket recorded in NominalProfile, RejectedTags, GateScale and README row 297;
- the unwritten composite 'retained_ticket ⇒ nominal_intensity's ticket';
- the 'anchor budget' and 'single-word score screen' parts of discard(E) recorded open in NominalPayment. The anchors need no discard; the score screen costs nominalHigh(w,1).
Not closed or not written:
- last is a free hypothesis hz, trivially satisfiable by z = max_y charge_w(N[y]). The content is z small: GateScale.gateLast gives z = 1 for w = gateScore and τ ≥ 1; that composite is not written.
- initial contains charge_w(univ\s.S), unbounded here. It is ≤ |univ\s.S| ≤ K0+1 under gateLast (w(y) ≤ 1) and RootPrograms' card bound; not written.
- The chain discard(retainTicket(unitCells E w)) ≤ discard(E) + nominalHigh(w,1) + nominalHigh(w,a) + e^{-b} (discard_ticket at unitCells E w, then discard_unitCells) is not stated here.
- Paying nominalHigh(w,1) ≤ 2e^{-τ} needs τ ≳ 2L + 2 log M + log log n. Then gateScale M ≈ 4τ·clockC·L⁴ = Θ(L⁵) and X stay polylogarithmic. So the τ = O(1) regime mentioned in GateScale's notes is incompatible with this screen.
- Also open: discard(E) (endpoint-transition and low-pass tags, geometric screens), the unused parameter v, Mixed, Allocation, hmult, hlog, (U14). No cost model. README row 297 needs updating.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-ticket-support (sha256 6848a790...); rechecked here.
-/

noncomputable section
namespace CriticalCounting.ForecastSwap.LiftedPulse

open Finset ForecastLayers ForecastLayers.Dyadic Chronology Branch
open Branch.Physical Seeds
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {d : ℕ}
  (P : PortNumbering G d) (s : HState V d) (t : ℕ)
  (r : Fin (PortNumbering.padExp t)) (E : Extra P s t r)
  (w : V → ℝ) (c : Coarse P s t r)

/-- Independent screen of each word, in addition to all existing
constraints. Subsequence rejection remains a whole-tag operation. -/
def unitCells : Extra P s t r :=
  fun k j u => E k j u ∧ Scored.cellScore P s t r k w j u ≤ 1

omit [DecidableRel G.Adj] in
/-- On a live draw a unit-score failure implies a *single* total
score violation. No union cost for the number of words appears. -/
theorem discard_unitCells (hw : ∀ y, 0 ≤ w y) :
    Branch.discard P s t r (unitCells P s t r E w) ≤
      Branch.discard P s t r E + nominalHigh P s t r w 1 := by
  unfold Branch.discard nominalHigh
  rw [← sum_add_distrib]
  refine sum_le_sum fun σ _ => ?_
  have hn : 0 ≤ P.wS s t σ := pmass_nonneg (μ := P.nomSeedLaw (rootDart s) t)
    (fun i z => (seedLaw_pos _ _ i z).le) σ
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ hn
  split
  · rename_i hl
    by_cases hp : passes P s t r E σ
    · let k := tag (positions r) σ
      let x := groups (positions r) σ
      have hh : 1 < ProductChord.total (Scored.cellScore P s t r k w) x := by
        by_contra! h
        apply hl.2
        intro j
        exact ⟨hp j,(single_le_sum
          (f := fun i => Scored.cellScore P s t r k w i (x i))
          (fun i _ => Scored.charge_nonneg hw _) (mem_univ j)).trans h⟩
      exact le_add_of_nonneg_of_le (by split <;> norm_num)
        (le_of_eq (if_pos ⟨hl.1,hh⟩).symm)
    · rw [if_pos ⟨hl.1,hp⟩]
      exact le_add_of_nonneg_right (by split <;> norm_num)
  · exact add_nonneg (by split <;> norm_num) (by split <;> norm_num)

omit [DecidableRel G.Adj] in
/-- Needed only for positive tags, so the zero-screen fallback of
screenLaw creates no spurious support. -/
theorem supported_extra (hc : positive P s t r E c)
    (j : Fin (cells r)) (u : NomBlocks P s t r j)
    (hu : 0 < passing P s t r E c j u) : E c j u := by
  have hh : passTest P s t r E c j u := by
    by_contra h
    unfold passing screenLaw at hu
    rw [if_neg (hc j).ne', if_neg h, zero_div] at hu
    exact lt_irrefl _ hu
  exact hh.1.1

omit [DecidableRel G.Adj] in
theorem retained_sub (j : Fin (cells r)) (u : NomBlocks P s t r j)
    {a b : ℝ} (h : retainTicket P s t r E w a b c j u) : E c j u := by
  unfold retainTicket at h
  split at h
  · exact h
  · exact False.elim h

/-- A deterministic comparison on a *single joint live draw*. -/
theorem baseline_cover (hinj : P.PortInj) (hd : 1 ≤ d) (hs : P.Good s)
    (x : Words P s t r) (hl : P.liveS s t (draw P s t r (rep P s t r c) x) = true) :
    Scored.baseline P s t r c ⊆
      (univ \ s.S) ∪ univ.biUnion (fun j => Scored.wordsAt P s t r c j (x j)) := by
  let σ := rep P s t r c
  let τ := draw P s t r σ x
  let p := P.Xs s t τ
  have hm : (P.histOf s p t).isSome = true := hl
  obtain ⟨st,hst⟩ := Option.isSome_iff_exists.mp hm
  have hh := (reconstructed P s t r σ hinj hd hs x hst).1
  have he : st.S = s.S \ univ.biUnion (fun j => Scored.wordsAt P s t r c j (x j)) := by
    have hu := erased_union (wordAt t r) (wordRow P s t r σ) x
      (turns P p) (wordRow_agrees P s t r σ x)
    exact ((replay P hinj s p (P.Xs_zero s t τ) t (P.decoded_step s hd t τ)).2
      st hst).trans (congrArg (fun D => s.S \ D) hu.symm)
  intro z hz
  unfold Scored.baseline at hz
  rcases mem_union.mp hz with ho | ha
  · exact mem_union_left _ ho
  by_cases hm : z ∈ s.S
  · refine mem_union_right _ ?_
    by_contra hn
    have hv : z ∈ st.S := by
      rw [he]
      exact mem_sdiff.mpr ⟨hm,hn⟩
    rw [hh] at hv
    exact (mem_sdiff.mp hv).2 (mem_union_left _ ha)
  · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,hm⟩)

variable {P s t r E w c} {a b : ℝ}

/-- A ticket costs a once, independent of the number of coarse anchors. -/
theorem liveTicket.baseline (h : liveTicket P s t r c E w a b)
    (hinj : P.PortInj) (hd : 1 ≤ d) (hs : P.Good s) (hw : ∀ y, 0 ≤ w y) :
    Scored.charge w (Scored.baseline P s t r c) ≤ Scored.charge w (univ \ s.S) + a := by
  have hex : ∃ x, liveLight P s t r c w a x := by
    by_contra! hn
    have hz : pexp (passing P s t r E c)
        (fun x => if liveLight P s t r c w a x then 1 else 0) = 0 := by
      simp [pexp,hn]
    exact (Real.exp_pos (-b)).not_ge (le_trans h hz.le)
  obtain ⟨x,hl,ha⟩ := hex
  refine (Scored.charge_mono hw (baseline_cover P s t r c hinj hd hs x hl)).trans ?_
  refine (Scored.charge_union hw _ _).trans (add_le_add le_rfl ?_)
  exact (Scored.charge_biUnion hw univ
    (fun j => Scored.wordsAt P s t r c j (x j))).trans ha

/-- A literal certificate, exposing exactly the initial and terminal
budgets. No root-derivative assumption is needed at this stage. -/
def scoredFromTicket (h : liveTicket P s t r c E w a b)
    (hinj : P.PortInj) (hd : 1 ≤ d) (hs : P.Good s) (hw : ∀ y, 0 ≤ w y)
    (hu : ∀ j u, 0 < passing P s t r E c j u → Scored.cellScore P s t r c w j u ≤ 1)
    (z : ℝ) (hz : ∀ y, Scored.charge w (insert y (G.neighborFinset y)) ≤ z)
    (v : ℝ) : Scored.Certificate P s t r c E v where
  w := w
  a := a
  b := b
  initial := Scored.charge w (univ \ s.S) + a
  terminal := z
  nonneg := hw
  fixed := h.baseline hinj hd hs hw
  last := hz
  word := hu
  witness := h.score

variable (P s t r E w c a b)

/-- The remaining terminal neighbourhood cap is purely deterministic. -/
theorem retained_scored (hinj : P.PortInj) (hd : 1 ≤ d) (hs : P.Good s)
    (hw : ∀ y, 0 ≤ w y)
    (hc : positive P s t r (retainTicket P s t r (unitCells P s t r E w) w a b) c)
    (z : ℝ) (hz : ∀ y, Scored.charge w (insert y (G.neighborFinset y)) ≤ z)
    (v : ℝ) :
    ∃ A : Scored.Certificate P s t r c (retainTicket P s t r (unitCells P s t r E w) w a b) v,
      A.w = w ∧ A.a = a ∧ A.b = b ∧ A.initial = Scored.charge w (univ \ s.S) + a ∧
      A.terminal = z ∧ liveTicket P s t r c (retainTicket P s t r (unitCells P s t r E w) w a b)
        A.w A.a A.b := by
  have h := (retained_ticket P s t r (unitCells P s t r E w) w a b c hc).2
  have he : ∀ j u, retainTicket P s t r (unitCells P s t r E w) w a b c j u →
      Scored.cellScore P s t r c w j u ≤ 1 := fun j u hp =>
    (retained_sub P s t r (unitCells P s t r E w) w c j u hp).2
  exact ⟨scoredFromTicket h hinj hd hs hw (fun j u hp => he j u
    (supported_extra P s t r _ c hc j u hp)) z hz v,rfl,rfl,rfl,rfl,rfl,h⟩

end CriticalCounting.ForecastSwap.LiftedPulse
