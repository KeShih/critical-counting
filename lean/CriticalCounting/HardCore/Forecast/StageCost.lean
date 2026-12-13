import CriticalCounting.HardCore.Forecast.StageCount

/-!
# D.2: paying one fixed-reference trial per shared stage

Charge the outgoing label at the pivot itself. The next physical
state (including the cumulative clock) is independent of this label.
No change is made to the probabilities of the slots, even on a stop.
The fixed-chart estimate B is an explicit input, not proved here.

Integration notes (review). Status: sound, read-only review. This is a conditional composition step of D.2 for one fixed target, in raw form, with no conditioning or strong Markov step. raw_tag_bill is generic: the physical transition ignores the label, and the label is chosen once per row. With label-preserving or vanishing unmarked rows and a uniform fixed-label trial ≤ B, the adaptive raw bill is ≤ B + B·raw(marks). paid_stage_cost composes this with StageCount.piece_stage_count. Inputs are hc (far mass ≤ ε < a and ChartBudget Θ < 1 for every piece and pivot) and hfixed (every live ToTarget piece J ∋ i with G(x, N_J) < a has fixed-reference raw trial ≤ B for every horizon from every start with clock ≤ T). The result is adaptive bill ≤ B(1 + 1/(1−Θ)), the paper's 'expected stage count 1 + 1/(1−Θ)' applied to per-stage costs. Charging the outgoing (retained-side) label at the crossing pivot matches the paper ('restart sharing there with their own references … from that row onward'). Once the target becomes individual its bill is zero, matching Δ_j = 0 thereafter; individual rows are paid elsewhere. This closes the combination half of StageCount's open item 'stopping decomposition combining the stage count with uniform per-stage costs'. The other half remains: hfixed is assumed and carries all the analytic per-stage content. That content is the pre-crossing O(a) hit bound and post-crossing C·M_δ visit bound (with their raw first-hit decomposition), (A4e) applied twice through the comparison end, the O(1) lifted-mask cost and the artificial-end term. hfixed is required for every ToTarget J, including sets with gaps above i that keepSide never generates from Ico l u; it could be restricted to intervals. Not done: identifying F with the (H1b) quantity Σ_j(‖Δ_j u‖² + ‖Δ_j^adj u‖²) on a fixed vector; deriving hc from plan_stage_count / stopped_chart_crossings (ε = L^{−(2m+2+r+δ)} < a); rows with clock > T (a RawClock tail); summing over targets; the positive-side two-way recursion with Θ^{2ϑ}; (H1), (H2), (A1)–(A4e) for lifted masked charts; the bare-to-erasure transfer. ToTarget.mask and refMask are preparatory and unused by paid_stage_cost. D.2 is not proved; (U14) is unaffected. No cost model.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-stage-cost (sha256 9c5b5ec1...; lint fix: one omit line); rechecked here.
-/

noncomputable section
open Finset
open scoped Classical

namespace CriticalCounting.ForecastSwap.LiftedPulse
open HardCore.Geometry RawRowTrial AngularLoss

variable {d : ℕ} {Z R : Type} {B : ℝ}

/-- The physical transition is independent of the current label.
The outgoing label is chosen once for all slots of the current row. -/
def tagNext (child : Z → Fin d → Z) (out : Z × R → R)
    (y : Z × R) (j : Fin d) : Z × R := (child y.1 j, out y)

/-- Compare with leaving the incoming reference fixed for the full
remaining horizon. A new reference can cost at most B at this same
pivot. The old reference need not have a small trial at a crossing. -/
theorem raw_tag_bill (child : Z → Fin d → Z) (out : Z × R → R)
    (M : Z × R → Prop) (ok : R → Prop) (F : R → Z → ℝ) (hB : 0 ≤ B)
    (hF : ∀ r z, 0 ≤ F r z)
    (hcarry : ∀ y : Z × R, ok y.2 → ok (out y))
    (hdrop : ∀ y : Z × R, ¬ M y → out y = y.2 ∨ ∀ z, F (out y) z = 0)
    (htrial : ∀ y : Z × R, ok y.2 → ∀ n, raw child (F (out y)) n y.1 ≤ B)
    (N : ℕ) (y : Z × R) (hy : ok y.2) :
    raw (tagNext child out) (fun v => F (out v) v.1) N y ≤
      raw child (F y.2) N y.1 + B * raw (tagNext child out) (stageMark M) N y ∧
    raw (tagNext child out) (fun v => F (out v) v.1) N y ≤
      B + B * raw (tagNext child out) (stageMark M) N y := by
  induction N generalizing y with
  | zero => simp [raw, hB]
  | succ N ih =>
    let rem := slotAvg fun j => raw (tagNext child out) (stageMark M) N (tagNext child out y j)
    have htail := slotAvg_mono fun j =>
      (ih (tagNext child out y j) (hcarry y hy)).1
    rw [slotAvg_add, slotAvg_mul] at htail
    have hpay : raw (tagNext child out) (fun v => F (out v) v.1) (N+1) y ≤
        raw child (F (out y)) (N+1) y.1 + B * rem := by
      rw [raw, raw, add_assoc]
      exact add_le_add le_rfl htail
    have hs : raw child (F (out y)) (N+1) y.1 ≤
        raw child (F y.2) (N+1) y.1 + B * stageMark M y := by
      by_cases hm : M y
      · rw [show stageMark M y = 1 by simp [stageMark, hm], mul_one]
        exact (htrial y hy _).trans
          (le_add_of_nonneg_left (raw_nonneg child (hF _) _ _))
      · rw [show stageMark M y = 0 by simp [stageMark, hm], mul_zero, add_zero]
        rcases hdrop y hm with h | h
        · rw [h]
        · exact raw_mono child (fun z => (h z).le.trans (hF _ z)) _ _
    have hm : raw (tagNext child out) (stageMark M) (N+1) y = stageMark M y + rem := by
      rw [raw]
    have h0 : 0 ≤ B * stageMark M y := mul_nonneg hB (by
      unfold stageMark; split_ifs <;> norm_num)
    rw [hm, mul_add, ← add_assoc, ← add_assoc B]
    exact ⟨hpay.trans (add_le_add hs le_rfl),
      hpay.trans (add_le_add ((htrial y hy _).trans (le_add_of_nonneg_right h0)) le_rfl)⟩

private lemma raw_pullback {child : Z → Fin d → Z} {next : R → Fin d → R}
    (view : Z → R) (h : ∀ z j, view (child z j) = next (view z) j)
    (f : R → ℝ) (n : ℕ) (z : Z) :
    raw child (fun x => f (view x)) n z = raw next f n (view z) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => simp only [raw, ih, h]

/-- No gap between a retained earlier index and the target. This is
needed to localize mask differences and need not hold for arbitrary
subsets of a cell. -/
def ToTarget (i : ℕ) (J : Finset ℕ) : Prop :=
  ∀ j ∈ J, ∀ k, j ≤ k → k ≤ i → k ∈ J

theorem toTarget_Ico {i l u : ℕ} (hi : i < u) : ToTarget i (Ico l u) := by
  intro j hj k hjk hki
  exact mem_Ico.2 ⟨(mem_Ico.1 hj).1.trans hjk, hki.trans_lt hi⟩

theorem ToTarget.keep {i : ℕ} {J : Finset ℕ} (h : ToTarget i J) (b c : ℕ) :
    ToTarget i (keepSide b c i J) := by
  unfold keepSide
  split_ifs
  · intro j hj k hjk hki
    exact mem_filter.2 ⟨h j (mem_filter.1 hj).1 k hjk hki, by omega⟩
  · intro j hj k hjk hki
    obtain ⟨hJ, hfar⟩ := mem_filter.1 hj
    exact mem_filter.2 ⟨h j hJ k hjk hki, by omega⟩
  · intro j hj; simp at hj

variable {V : Type} [DecidableEq V]

/-- The reference retains just emissions strictly before J. A common
fixed mask may overlap other emissions or labels arbitrarily. -/
def refMask (common : Finset V) (emit : ℕ → Finset V) (i : ℕ) (J : Finset ℕ) :
    Finset V :=
  common ∪ ((range i).filter (fun k => ∀ j ∈ J, k < j)).biUnion emit

/-- The actual pair (either choice of extra local erasures) and the
common reference agree off the current zone. -/
theorem ToTarget.mask {i : ℕ} {J : Finset ℕ} (h : ToTarget i J) (hi : i ∈ J)
    (common : Finset V) (emit N : ℕ → Finset V)
    (hem : ∀ k < i, emit k ⊆ N k) (extra : Finset V) (hex : extra ⊆ N i)
    {z : V} (hz : z ∉ J.biUnion N) :
    z ∈ common ∪ (range i).biUnion emit ∪ extra ↔ z ∈ refMask common emit i J := by
  unfold refMask
  simp only [mem_union]
  constructor
  · rintro ((h0 | h0) | h0)
    · exact Or.inl h0
    · obtain ⟨k, hk, hzk⟩ := mem_biUnion.1 h0
      refine Or.inr (mem_biUnion.2 ⟨k, mem_filter.2 ⟨hk, ?_⟩, hzk⟩)
      intro j hj
      by_contra hn
      have hk' := mem_range.1 hk
      exact hz (mem_biUnion.2 ⟨k, h j hj k (le_of_not_gt hn) hk'.le, hem k hk' hzk⟩)
    · exact (hz (mem_biUnion.2 ⟨i, hi, hex h0⟩)).elim
  · rintro (h0 | h0)
    · exact Or.inl (Or.inl h0)
    · obtain ⟨k, hk, hzk⟩ := mem_biUnion.1 h0
      exact Or.inl (Or.inr (mem_biUnion.2 ⟨k, (mem_filter.1 hk).1, hzk⟩))

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {I : Finset ℕ} (P : PortNumbering G d) (w : List V)
  (b i : ℕ) (a : ℝ) (c : {J : Finset ℕ // J ⊆ I} → V → ℕ)

abbrev PieceTag (I : Finset ℕ) := {J : Finset ℕ // J ⊆ I}

/-- The label for the row at the current pivot, before choosing a slot. -/
def outgoing (y : PieceRow P I) : PieceTag I :=
  if pieceCross P w i a y then
    ⟨keepSide b (pieceCenter P c y) i y.2.val, (keepSide_far _ _ _ _).trans
      ((filter_subset _ _).trans y.2.property)⟩ else y.2

theorem outgoing_eq (y : PieceRow P I) (j : Fin d) :
    (pieceNext P w b i a c y j).2 = outgoing P w b i a c y := rfl

theorem outgoing_toTarget {y : PieceRow P I} (hy : ToTarget i y.2.val) :
    ToTarget i (outgoing P w b i a c y).val := by
  unfold outgoing
  split_ifs
  · exact hy.keep _ _
  · exact hy

/-- Quiet rows are below the threshold by definition. At a crossing
the outgoing retained side starts at this very pivot with mass at most
ε, not at the pivot of a successor. -/
theorem outgoing_small (hd : 2 ≤ d) {ε : ℝ} (hε : ε < a)
    {y : PieceRow P I} {s : HState V d} (hs : y.1.val = some s)
    (hi : i ∈ (outgoing P w b i a c y).val)
    (hc : (∑ k ∈ y.2.val.filter (fun k => Far b (c y.2 s.x) k),
      greenN G d s.x (nbAt G w k)) ≤ ε) :
    greenN G d s.x ((outgoing P w b i a c y).val.biUnion (nbAt G w)) < a := by
  by_cases h : pieceCross P w i a y
  · exact (pieceNext_small P w (b := b) (c := c) h hs hc ⟨0, by omega⟩).trans_lt hε
  · rw [outgoing, if_neg h] at hi ⊢
    exact lt_of_not_ge fun hbig => h ⟨hi, s, hs, hbig⟩

/-- A fixed label sees the same live slot and the same accumulated
transport clock as a varying label. Equality at the cutoff is kept. -/
def fixedBill (view : Z → Slot P) (clock : Z → ℝ) (T : ℝ)
    (F : PieceTag I → Z → ℝ) (J : PieceTag I) (z : Z) : ℝ :=
  if i ∈ J.val ∧ (view z).val ≠ none ∧ clock z ≤ T then F J z else 0

omit [DecidableEq V] [Fintype V] [DecidableRel G.Adj] in
private lemma fixedBill_nonneg {view : Z → Slot P} {clock : Z → ℝ} {T : ℝ}
    {F : PieceTag I → Z → ℝ} (h : ∀ J z, 0 ≤ F J z) (J : PieceTag I) (z : Z) :
    0 ≤ fixedBill P i view clock T F J z := by
  unfold fixedBill
  split
  · exact h J z
  · exact le_rfl

private lemma fixedBill_off {view : Z → Slot P} {clock : Z → ℝ} {T : ℝ}
    {F : PieceTag I → Z → ℝ} (child : Z → Fin d → Z)
    (hstep : ∀ z j, view (child z j) = step P (view z) j)
    (hclock : ∀ z j, clock z ≤ clock (child z j)) (J : PieceTag I) (n : ℕ) (z : Z)
    (h : ¬(i ∈ J.val ∧ (view z).val ≠ none ∧ clock z ≤ T)) :
    raw child (fixedBill P i view clock T F J) n z = 0 := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    have hh (j : Fin d) : raw child (fixedBill P i view clock T F J) n (child z j) = 0 := by
      apply ih
      rintro ⟨hi, hlive, ht⟩
      refine h ⟨hi, ?_, (hclock z j).trans ht⟩
      intro hx
      apply hlive
      rw [hstep]
      simp [step, hx]
    rw [raw, show fixedBill P i view clock T F J z = 0 by rw [fixedBill, if_neg h]]
    simp [hh, slotAvg]

/-- Carry only the piece label in addition to Z. The transition on Z
and the cutoff are never reset by the split. -/
def currentPiece (view : Z → Slot P) (y : Z × PieceTag I) : PieceRow P I :=
  (view y.1, y.2)

def rowTag (view : Z → Slot P) (y : Z × PieceTag I) : PieceTag I :=
  outgoing P w b i a c (currentPiece P view y)

/-- Conditional D.2 stage payment for a single target.

The analytic input hfixed is the full nonnegative trial with one
reference frozen at a live, small-mass start with a compatible piece.
It need not be uniform on gapped subsets or on large-mass starts.
After restricting to the common cumulative transport cutoff, the
fixed test still covers prospective slot costs of that reference at
its own parent. No calculation of B from (A4e) is asserted. -/
theorem paid_stage_cost (hd : 2 ≤ d) (hinj : P.PortInj)
    {ε Θ : ℝ} (hε : ε < a) (hΘ : Θ < 1)
    (hc : ∀ (J : PieceTag I) (x : V),
      (∑ j ∈ J.val.filter (fun k => Far b (c J x) k), greenN G d x (nbAt G w j)) ≤ ε ∧
      ChartBudget G d x ((J.val.filter (fun k => Far b (c J x) k)).biUnion (nbAt G w)) a Θ)
    (child : Z → Fin d → Z) (view : Z → Slot P)
    (hstep : ∀ z j, view (child z j) = step P (view z) j)
    (clock : Z → ℝ) (T : ℝ) (hclock : ∀ z j, clock z ≤ clock (child z j))
    (F : PieceTag I → Z → ℝ) (hF : ∀ J z, 0 ≤ F J z) (hB : 0 ≤ B)
    (hfixed : ∀ (J : PieceTag I) (z : Z) (s : HState V d), (view z).val = some s →
      clock z ≤ T → ToTarget i J.val → i ∈ J.val →
      greenN G d s.x (J.val.biUnion (nbAt G w)) < a →
      ∀ n, raw child (fixedBill P i view clock T F J) n z ≤ B)
    (N : ℕ) (y : Z × PieceTag I) (hy : ToTarget i y.2.val) :
    raw (tagNext child (rowTag P w b i a c view))
      (fun v => fixedBill P i view clock T F (rowTag P w b i a c view v) v.1) N y ≤
        B * (1 + (1-Θ)⁻¹) := by
  let out := rowTag P w b i a c view
  let read : Z × PieceTag I → PieceRow P I := currentPiece P view
  let M := fun z => pieceRestart P w b i a c (read z)
  let ok : PieceTag I → Prop := fun J => ToTarget i J.val
  let W := fixedBill P i view clock T F
  have hproj : ∀ z j, read (tagNext child out z j) = pieceNext P w b i a c (read z) j := by
    intro z j
    apply Prod.ext
    · exact hstep z.1 j
    · rfl
  have hcarry : ∀ z : Z × PieceTag I, ok z.2 → ok (out z) := by
    intro z hz
    exact outgoing_toTarget P w b i a c (y := read z) hz
  have hdrop : ∀ z, ¬M z → out z = z.2 ∨ ∀ x, W (out z) x = 0 := by
    intro z hz
    by_cases h : pieceCross P w i a (read z)
    · right
      have hn : i ∉ (out z).val :=
        fun hmem => hz ((pieceNext_iff P w (b := b) (c := c) h ⟨0, by omega⟩).mp hmem)
      intro x
      simp [W, fixedBill, hn]
    · left
      change outgoing P w b i a c (read z) = (read z).2
      exact if_neg h
  have htrial : ∀ z : Z × PieceTag I, ok z.2 → ∀ n, raw child (W (out z)) n z.1 ≤ B := by
    intro z hz n
    by_cases h : i ∈ (out z).val ∧ (view z.1).val ≠ none ∧ clock z.1 ≤ T
    · obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 h.2.1
      exact hfixed (out z) z.1 s hs h.2.2 (hcarry z hz) h.1
        (outgoing_small P w b i a c hd hε (y := read z) hs h.1 (hc z.2 s.x).1) n
    · exact (fixedBill_off P i (F := F) child hstep hclock (out z) n z.1 h).le.trans hB
  have hbill := (raw_tag_bill child out M ok W hB
    (fixedBill_nonneg P i hF) hcarry hdrop htrial N y hy).2
  have hcnt := (piece_stage_count P w hd hinj b i c hΘ (fun J x => (hc J x).2) N (read y)).2
  have heq : raw (tagNext child out) (stageMark M) N y =
      raw (pieceNext P w b i a c) (stageMark (pieceRestart P w b i a c)) N (read y) :=
    raw_pullback read hproj (stageMark (pieceRestart P w b i a c)) N y
  refine hbill.trans ?_
  rw [heq]
  have hh := mul_le_mul_of_nonneg_left hcnt hB
  rw [mul_add, mul_one] at hh
  exact hh

end CriticalCounting.ForecastSwap.LiftedPulse
