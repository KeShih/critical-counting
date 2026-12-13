import CriticalCounting.HardCore.Forecast.PhysicalCrossing

/-!
# Uniformly weighted D.2 restarts for a fixed target

An enriched state carries the current target zone. Quiet transitions
can only shrink that zone. At a marked state all child zones fit inside
one fresh set with a physical ChartBudget. No strong-Markov theorem or
conditioning at a restart is needed.

Integration notes (review). Status: sound; read-only review, no Lean run.

What the module proves. raw_stage_bounds is a generic lemma. On any enrichment Y that projects onto the physical slot tree via step P, suppose:
- marks lie on live rows with G(x, zone) ≥ a;
- zones only shrink at unmarked rows;
- at a marked row with pivot x, all child zones lie in one U with ChartBudget G d x U a Θ, where Θ < 1.
Then raw (P(v), uniform 1/d slot-average) mark occupation is ≤ (1-Θ)^{-1} for every horizon and every start row. The proof carries the invariant 'marks ≤ C·marks inside any superset T of the current zone'. ChartBudget is used as a bound that is uniform over restart states, so no conditioning or strong Markov step is needed.

The fixed-target piece process. One target index i ∈ I is fixed. A row is (Slot, J ⊆ I). At a crossing (i ∈ J, live, G(x, ∪_J N_j) ≥ a) the children keep only the side of J beyond the window of the pre-chosen centre c(J,x) that contains i, or ∅ if i is within distance b (i is then individual). Quiet rows keep J. The slot coordinate is exactly step P. The second coordinate is a label only.

Results:
- plan_stage_count: from any CrossingPlan (as supplied off the single bare-law event E by stopped_chart_crossings) and with Θ = L^{-r} < 1, it uses the plan's partition and its centres, chosen before i, a, Q, N and y. It shows raw crossings ≤ (1-L^{-r})^{-1} and 1 + raw restarts ≤ 1 + (1-L^{-r})^{-1} for all thresholds 0 < a ≤ ... with a^{-1} ≤ L^m.
- pieceNext_iff: a restart happens exactly when i is far from the centre.
- pieceNext_small: the retained zone has initial mass ≤ ε at the current pivot.

Closes: the D.2 stage iteration 1 + 1/(1-Θ) of PhysicalCrossing's open list, for a single fixed target in raw form, with Θ the single-restart ChartBudget bound.

Caveats:
- The second conjunct (1 + restarts ≤ 1 + C) follows at once from the first, since restarts ⊆ crossings. It restates the paper's count; it is not an additional estimate.
- The count is an upper bound. Crossings in the last layer, crossings after a target hit, and dead or inactive roots (the initial 1) are all counted.
- The composition with stopped_chart_crossings (off E, for every prefix) is not stated as a theorem.

Still open in D.2:
- the positive-side two-way recursion with Θ^{2ϑ}, weighted by conditional-ratio powers of K*, and the per-piece total C(2b0+1)||u||^2 summed over targets;
- the stopping decomposition that combines the stage count with uniform per-stage costs: the pre-crossing O(a) hit bound and the post-crossing CM_δ visit bound;
- (H1), (H1b), (H2) and (A1)–(A4e) for the lifted masked charts. 'Chart' here is the static Slot P tree, not the paper's chart;
- transfer of the bare-law event E to the erasure word law at density e^{CL};
- artificial ends.

D.2 is not proved. Enrichments are restricted to Y : Type. There is no cost model.

The repo file differs from the packet copy by one 'omit [Fintype V] in' line (lint fix). Contributed through the Dot handoff resumed-forecast-20261213/hc-stage-count.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-stage-count (sha256 0c17f65d...; lint fix: one omit line); rechecked here.
-/

noncomputable section
open Finset
open scoped Classical

namespace CriticalCounting.ForecastSwap.LiftedPulse
open HardCore.Geometry RawRowTrial AngularLoss

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {d : ℕ} {Y : Type} {a Θ : ℝ}

/-- Unit charge on a crossing. -/
def stageMark (M : Y → Prop) (y : Y) : ℝ := if M y then 1 else 0

/-- Marked states whose tested zone lies in one fixed set U. -/
def stageIn (M : Y → Prop) (zone : Y → Finset V) (U : Finset V) (y : Y) : ℝ :=
  if M y ∧ zone y ⊆ U then 1 else 0

omit [Fintype V] in
private lemma stageIn_nonneg (M : Y → Prop) (zone : Y → Finset V) (U : Finset V)
    (y : Y) : 0 ≤ stageIn M zone U y := by
  unfold stageIn
  split_ifs <;> norm_num

/-- The stronger second bound is the induction invariant: it pays for
all remaining marked states by charging the marked occupations seen
inside any superset of the current zone. At a marked row y, apply it
to the children with the same fresh U, then use the (N+1)-layer
chart bound at y to cover their N-layer averages. -/
theorem raw_stage_bounds (hd : 2 ≤ d) (P : PortNumbering G d) (hinj : P.PortInj)
    (child : Y → Fin d → Y) (chartView : Y → Slot P)
    (hstep : ∀ y i, chartView (child y i) = step P (chartView y) i)
    (M : Y → Prop) (zone : Y → Finset V) (hΘ : Θ < 1)
    (hmark : ∀ y, M y → ∃ s, (chartView y).val = some s ∧ a ≤ greenN G d s.x (zone y))
    (hquiet : ∀ y, ¬M y → ∀ i, zone (child y i) ⊆ zone y)
    (hnext : ∀ y, M y → ∀ s, (chartView y).val = some s →
      ∃ U, ChartBudget G d s.x U a Θ ∧ ∀ i, zone (child y i) ⊆ U) :
    ∀ N y, raw child (stageMark M) N y ≤ (1-Θ)⁻¹ ∧
      ∀ T, zone y ⊆ T →
        raw child (stageMark M) N y ≤ (1-Θ)⁻¹ * raw child (stageIn M zone T) N y := by
  let C := (1-Θ)⁻¹
  have hC : 0 ≤ C := (inv_pos.mpr (sub_pos.mpr hΘ)).le
  have heq : 1+C*Θ = C := by
    have hi : C*(1-Θ) = 1 := inv_mul_cancel₀ (sub_pos.mpr hΘ).ne'
    linarith only [hi]
  have htest (U : Finset V) : CrossingTest P chartView U a (stageIn M zone U) := by
    constructor
    · intro y; unfold stageIn; split_ifs <;> norm_num
    · intro y hy
      by_cases hh : M y ∧ zone y ⊆ U
      · obtain ⟨s, hs, hbig⟩ := hmark y hh.1
        exact ⟨s, hs, zone y, hh.2, hbig⟩
      · simp [stageIn, hh] at hy
  intro N
  induction N with
  | zero =>
    intro y
    exact ⟨hC, fun _ _ => by simp [raw]⟩
  | succ N ih =>
    intro y
    by_cases hm : M y
    · obtain ⟨s, hs, -⟩ := hmark y hm
      obtain ⟨U, hB, hU⟩ := hnext y hm s hs
      have hraw := hB.2 P hinj Y child chartView hstep _ (htest U) (N+1) y s hs rfl
      have htail : slotAvg (fun i => raw child (stageMark M) N (child y i)) ≤ C * Θ := by
        calc
          _ ≤ slotAvg (fun i => C * raw child (stageIn M zone U) N (child y i)) :=
            slotAvg_mono fun i => (ih _).2 U (hU i)
          _ = C * slotAvg (fun i => raw child (stageIn M zone U) N (child y i)) :=
            slotAvg_mul C _
          _ ≤ _ := by
            rw [raw] at hraw
            exact mul_le_mul_of_nonneg_left
              ((le_add_of_nonneg_left (stageIn_nonneg M zone U y)).trans hraw) hC
      have hbound : raw child (stageMark M) (N+1) y ≤ C := by
        rw [raw, show stageMark M y = 1 by simp [stageMark, hm]]
        exact (add_le_add le_rfl htail).trans_eq heq
      refine ⟨hbound, ?_⟩
      intro T hT
      refine hbound.trans (le_mul_of_one_le_right hC ?_)
      rw [raw, show stageIn M zone T y = 1 by simp [stageIn, hm, hT]]
      exact le_add_of_nonneg_right (div_nonneg
        (sum_nonneg fun i _ => raw_nonneg child (stageIn_nonneg M zone T) N (child y i))
        (Nat.cast_nonneg _))
    · have hz : stageMark M y = 0 := by simp [stageMark, hm]
      constructor
      · rw [raw, hz, zero_add]
        exact slotAvg_le_const hd _ fun i => (ih (child y i)).1
      · intro T hT
        have hz' : stageIn M zone T y = 0 := by simp [stageIn, hm]
        rw [raw, hz, zero_add, raw, hz', zero_add, ← slotAvg_mul]
        exact slotAvg_mono fun i => (ih _).2 T ((hquiet y hm i).trans hT)

/-- At a split, retain the side containing i, or stop sharing if
the target itself lies in the short window. -/
def keepSide (b c i : ℕ) (J : Finset ℕ) : Finset ℕ :=
  if b < c-i then J.filter fun j => b < c-j
  else if b < i-c then J.filter fun j => b < j-c
  else ∅

theorem keepSide_far (b c i : ℕ) (J : Finset ℕ) :
    keepSide b c i J ⊆ J.filter (fun j => Far b c j) := by
  unfold keepSide
  split_ifs
  · intro j hj
    obtain ⟨hJ, h⟩ := mem_filter.1 hj
    exact mem_filter.2 ⟨hJ, Or.inl h⟩
  · intro j hj
    obtain ⟨hJ, h⟩ := mem_filter.1 hj
    exact mem_filter.2 ⟨hJ, Or.inr h⟩
  · exact empty_subset _

theorem keepSide_target (b c i : ℕ) (J : Finset ℕ) :
    i ∈ keepSide b c i J ↔ i ∈ J ∧ Far b c i := by
  by_cases h : b < c-i
  · simp [keepSide, h, Far]
  by_cases h' : b < i-c
  · simp [keepSide, h, h', Far]
  · simp [keepSide, h, h', Far]

variable {I : Finset ℕ}

abbrev PieceRow (P : PortNumbering G d) (I : Finset ℕ) :=
  Slot P × {J : Finset ℕ // J ⊆ I}

variable (P : PortNumbering G d) (w : List V)

def pieceZone (y : PieceRow P I) : Finset V := y.2.val.biUnion (nbAt G w)

def pieceCross (i : ℕ) (a : ℝ) (y : PieceRow P I) : Prop :=
  i ∈ y.2.val ∧ ∃ s, y.1.val = some s ∧ a ≤ greenN G d s.x (pieceZone P w y)

def pieceCenter (c : {J : Finset ℕ // J ⊆ I} → V → ℕ) (y : PieceRow P I) : ℕ :=
  (y.1.val.map fun s => c y.2 s.x).getD 0

def pieceNext (b i : ℕ) (a : ℝ) (c : {J : Finset ℕ // J ⊆ I} → V → ℕ)
    (y : PieceRow P I) (j : Fin d) : PieceRow P I :=
  (step P y.1 j, if pieceCross P w i a y then
    ⟨keepSide b (pieceCenter P c y) i y.2.val, (keepSide_far _ _ _ _).trans
      ((filter_subset _ _).trans y.2.property)⟩ else y.2)

def pieceRestart (b i : ℕ) (a : ℝ) (c : {J : Finset ℕ // J ⊆ I} → V → ℕ)
    (y : PieceRow P I) : Prop :=
  pieceCross P w i a y ∧ Far b (pieceCenter P c y) i

/-- A crossing contributes a new shared stage precisely when the target
remains active. This decision is made before the next slot is exposed. -/
theorem pieceNext_iff {b i : ℕ} {c : {J : Finset ℕ // J ⊆ I} → V → ℕ}
    {y : PieceRow P I} (hy : pieceCross P w i a y) (j : Fin d) :
    i ∈ (pieceNext P w b i a c y j).2.val ↔ pieceRestart P w b i a c y := by
  simp [pieceNext, pieceRestart, hy, keepSide_target, hy.1]

/-- One potential shared stage at the root and one per retained-side
crossing. An absent or inactive initial row is allowed; in that case
the initial 1 is an upper bound. No conditional law at a restart. -/
theorem piece_stage_count (hd : 2 ≤ d) (hinj : P.PortInj)
    (b i : ℕ) (c : {J : Finset ℕ // J ⊆ I} → V → ℕ) (hΘ : Θ < 1)
    (hc : ∀ (J : {J : Finset ℕ // J ⊆ I}) (x : V), ChartBudget G d x
      ((J.val.filter (fun k => Far b (c J x) k)).biUnion (nbAt G w)) a Θ)
    (N : ℕ) (y : PieceRow P I) :
    raw (pieceNext P w b i a c) (stageMark (pieceCross P w i a)) N y ≤ (1-Θ)⁻¹ ∧
    1 + raw (pieceNext P w b i a c) (stageMark (pieceRestart P w b i a c)) N y ≤
      1 + (1-Θ)⁻¹ := by
  let child := pieceNext P w b i a c
  let M : PieceRow P I → Prop := pieceCross P w i a
  have hquiet : ∀ z, ¬M z → ∀ j, pieceZone P w (child z j) ⊆ pieceZone P w z := by
    intro z hz j
    change ¬pieceCross P w i a z at hz
    simp [pieceZone, child, pieceNext, hz]
  have hnext : ∀ z, M z → ∀ s, z.1.val = some s →
      ∃ U, ChartBudget G d s.x U a Θ ∧ ∀ j, pieceZone P w (child z j) ⊆ U := by
    intro z hz s hs
    change pieceCross P w i a z at hz
    refine ⟨_, hc z.2 s.x, ?_⟩
    intro j
    unfold pieceZone
    apply biUnion_subset_biUnion_of_subset_left
    have he : pieceCenter P c z = c z.2 s.x := by simp [pieceCenter, hs]
    simp only [child, pieceNext, hz, if_true, he]
    exact keepSide_far _ _ _ _
  have hbound := (raw_stage_bounds hd P hinj child Prod.fst (fun _ _ => rfl) M
    (pieceZone P w) hΘ (fun _ hm => hm.2) hquiet hnext N y).1
  refine ⟨hbound, add_le_add le_rfl ((raw_mono child ?_ N y).trans hbound)⟩
  intro z
  by_cases h : pieceRestart P w b i a c z
  · simp [stageMark, h, M, h.1]
  · rw [stageMark, if_neg h]
    unfold stageMark
    split_ifs <;> norm_num

/-- At the pivot that triggers a split the retained side already has
small mass. Thus it cannot recross at that same pivot when ε<a, and
has no target there when ε<1. -/
theorem pieceNext_small {b i : ℕ} {c : {J : Finset ℕ // J ⊆ I} → V → ℕ} {ε : ℝ}
    {y : PieceRow P I} {s : HState V d} (hy : pieceCross P w i a y)
    (hs : y.1.val = some s)
    (hc : (∑ k ∈ y.2.val.filter (fun k => Far b (c y.2 s.x) k),
      greenN G d s.x (nbAt G w k)) ≤ ε) (j : Fin d) :
    greenN G d s.x (pieceZone P w (pieceNext P w b i a c y j)) ≤ ε := by
  have he : pieceCenter P c y = c y.2 s.x := by simp [pieceCenter, hs]
  have hsub : pieceZone P w (pieceNext P w b i a c y j) ⊆
      (y.2.val.filter (fun k => Far b (c y.2 s.x) k)).biUnion (nbAt G w) := by
    unfold pieceZone
    apply biUnion_subset_biUnion_of_subset_left
    simp only [pieceNext, hy, if_true, he]
    exact keepSide_far _ _ _ _
  exact (greenN_le_indexed hsub s.x d).trans hc

/-- Apply the actual common crossing plan. Centre choices precede
the threshold, chart and target. The stage bound is per fixed target;
summing the positive transported norms across targets is distinct. -/
theorem plan_stage_count {b κ e δ : ℕ} {L : ℝ} (hd : 2 ≤ d)
    (hw : CrossingPlan G d b κ e δ L w) (m r : ℕ) (hΘ : (L^r)⁻¹ < 1) :
    ∃ (K : ℕ) (u : ℕ → ℕ),
      (K:ℝ) ≤ L^(κ+10+e+6*m+3*r+3*δ) ∧
      u 0 = 0 ∧ u K = w.length ∧ (∀ k < K, u k < u (k+1)) ∧
      ∀ k < K,
        let I := Ico (u k) (u (k+1))
        ∃ c : {J : Finset ℕ // J ⊆ I} → V → ℕ,
          (∀ (J : {J : Finset ℕ // J ⊆ I}) (x : V), (J.val.filter (fun j => ¬Far b (c J x) j)).card ≤ 2*b+1 ∧
            (∑ j ∈ J.val.filter (fun j => Far b (c J x) j),
              greenN G d x (nbAt G w j)) ≤ (L^(2*m+2+r+δ))⁻¹) ∧
          ∀ a : ℝ, 0 < a → a⁻¹ ≤ L^m →
          ∀ (Q : PortNumbering G d), Q.PortInj → ∀ (i N : ℕ) (y : PieceRow Q I),
            raw (pieceNext Q w b i a c) (stageMark (pieceCross Q w i a)) N y ≤
              (1-(L^r)⁻¹)⁻¹ ∧
            1 + raw (pieceNext Q w b i a c) (stageMark (pieceRestart Q w b i a c)) N y ≤
              1 + (1-(L^r)⁻¹)⁻¹ := by
  obtain ⟨-, K, u, hK, h0, hlen, hinc, hcell⟩ := hw m r
  refine ⟨K, u, hK, h0, hlen, hinc, ?_⟩
  intro k hk
  let I := Ico (u k) (u (k+1))
  choose c hc using fun (J : {J : Finset ℕ // J ⊆ I}) (x : V) =>
    (hcell k hk).2 J.val J.property x
  refine ⟨c, fun J x => ⟨(hc J x).1, (hc J x).2.1⟩, ?_⟩
  intro a ha hm Q hinj i N y
  exact piece_stage_count Q w hd hinj b i c hΘ
    (fun J x => ((hc J x).2.2 a ha hm).2.2) N y

end CriticalCounting.ForecastSwap.LiftedPulse
