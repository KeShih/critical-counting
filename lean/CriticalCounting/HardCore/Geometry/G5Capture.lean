import CriticalCounting.HardCore.Geometry.G5
import CriticalCounting.HardCore.Walk.ScoreExpectation
import CriticalCounting.HardCore.Walk.StoppedG4
import CriticalCounting.HardCore.Walk.Visits.G1

/-!
# Finite cap in the closing clause of (G5), and the restart estimate of D.2

The gap between the full Green kernel and its inclusive cap is nonnegative
even when the cap exceeds the graph size. On a (G5) cell, bound the gap
outside the short window by the entire far contribution, and inside by
at most (2b+1)(d+2) individual endpoint tails. This argument counts every
index once; overlaps of neighbourhoods need no disjointness assumption.

Integration notes (review). Scope: the closing 'Consequently' clause of (G5) (Appendix C.2) and the D.2 next-crossing estimate Θ, for the bare run. `SmallCell G d b w I ε` is exactly the cell conjunct of `Geometry.WindowReady` (and of `WindowScale.AnytimeWindows`) at a cell I = Ico (a k) (a (k+1)): use `fun y => hcent k hk y`. Its card clause is automatic (`window_size`). With R = `captureRadius d b H a` = ⌈4(2b+1)(d+2)H/a⌉, `SmallCell.capture` proves G(y,S) ≥ a > 4ε ⇒ G_{≤R}(y,S) ≥ a/2 for every S ⊆ ⋃_{i∈I} N_i, and `capture_indexed` proves the same for indexed sums over J ⊆ I. With S = N_J for an interval J ⊆ I this is the paper's clause, with C_d = 4(d+2)H_d. `SmallCell.crossing_le` and `SmallCell.restart` prove Pr[E] ≤ 2(R+1)·K_d log(2n)·ε/a. This holds for the unconditioned bare stopped law from any live history x::p, including loose starts. E is any event on the final word that has a position (X_0 included) where some subset of the far-neighbourhood union of the (G5) centre at x has Green mass ≥ a. The constants are d-only: H_d = `captureH d` = g1Const d M 242 and K_d = 2·`captureM d`^2·(d+2). By unfolding these equal the H of `stopped_windows_of_G4` and `Walk.bubbleConst d`, but no rfl lemma is stated here. `no_hit_of_greenN_lt_one` gives 'no target reached' at rows with G(·,S) < 1. The consumer must supply a ≤ 1 (before crossing) and ε < 1 (at a restart row). Neither follows from a > 4ε. Not covered: the stage iteration of D.2 (expected stage count ≤ 1 + 1/(1−Θ), a strong-Markov split of runProb at the first crossing); the pre-crossing O(a) hit bound, charts, K* sharing, masks, (H1) and (H1b); and the transfer from the bare run to runs with prior erasures (the consumer-side coupling item). `charge_to_occupations` is a generic Markov-type occupation bound that could move next to `ScoreExpectation`. No cost model is involved.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-g5-capture (sha256 3b29c532...); rechecked here.
-/

noncomputable section
open Finset Real
open scoped Classical
set_option linter.unusedSectionVars false

namespace CriticalCounting.HardCore.Geometry
open CriticalCounting.HardCore.Walk

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {d b : ℕ} {w : List V} {y : V} {I J : Finset ℕ}
  {H ε a : ℝ}

/-- The lengths omitted by the inclusive cap R are R+1, ..., n-1.
Use the sharp finite telescoping bound, starting at denominator R+2. -/
theorem green_endpoint_tail (hH : 0 ≤ H)
    (hpt : ∀ j x z, greenJ G d j x z ≤ H / ((j:ℝ)+1)^2) (R : ℕ) (x z : V) :
    green G d x z - greenLe G d R x z ≤ H / ((R:ℝ)+1) := by
  by_cases hn : Fintype.card V ≤ R+1
  · rw [greenLe_eq_green hn, sub_self]; positivity
  have hn' : R+1 ≤ Fintype.card V := by omega
  calc
    _ = ∑ j ∈ Ico (R+1) (Fintype.card V), greenJ G d j x z := by
      exact (sum_Ico_eq_sub (fun j => greenJ G d j x z) hn').symm
    _ ≤ ∑ j ∈ Ico (R+1) (Fintype.card V), H / ((j:ℝ)+1)^2 :=
      sum_le_sum fun j _ => hpt j x z
    _ = H * ∑ j ∈ Ico (R+1) (Fintype.card V), (((j+1 : ℕ):ℝ)^2)⁻¹ := by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by push_cast; ring
    _ ≤ H * ∑ j ∈ Ioc (R+1) (Fintype.card V), ((j:ℝ)^2)⁻¹ := by
      refine mul_le_mul_of_nonneg_left ?_ hH
      refine sum_le_sum_of_injOn' (fun j => j+1) ?_ ?_ (fun _ _ => le_rfl)
        fun _ _ => by positivity
      · intro j _ k _ hj; simp only at hj; omega
      · intro j hj; rw [mem_Ico] at hj; rw [mem_Ioc]; omega
    _ ≤ H * ((((R+1 : ℕ):ℝ))⁻¹ - (Fintype.card V : ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left (sum_Ioc_inv_sq_le_sub (by omega) hn') hH
    _ ≤ H * (((R+1 : ℕ):ℝ))⁻¹ :=
      mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hH
    _ = _ := by rw [Nat.cast_add, Nat.cast_one, div_eq_mul_inv]

/-- The exact radius; there is no requirement that it be smaller than n. -/
def captureRadius (d b : ℕ) (H a : ℝ) : ℕ :=
  ⌈4 * (2*(b:ℝ)+1) * ((d:ℝ)+2) * H / a⌉₊

private lemma radius_bound (ha : 0 < a) (d b : ℕ) (H : ℝ) :
    (2*(b:ℝ)+1) * (((d:ℝ)+2) * (H / ((captureRadius d b H a : ℝ)+1))) ≤ a/4 := by
  have hr : 4 * (2*(b:ℝ)+1) * ((d:ℝ)+2) * H / a ≤ (captureRadius d b H a : ℝ) :=
    Nat.le_ceil _
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith only [(div_le_iff₀ ha).1 hr, ha]

/-- The centre and tail hypotheses produced by the actual (G5) partition. -/
def SmallCell (G : SimpleGraph V) [DecidableRel G.Adj] (d b : ℕ)
    (w : List V) (I : Finset ℕ) (ε : ℝ) : Prop :=
  ∀ x, ∃ c, (I.filter (fun i => ¬Far b c i)).card ≤ 2*b+1 ∧
    ∑ i ∈ I.filter (fun i => Far b c i), greenN G d x (nbAt G w i) ≤ ε

private lemma lost_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    (d R : ℕ) (x z : V) : 0 ≤ green G d x z - greenLe G d R x z :=
  sub_nonneg.2 (greenS_le_green _ _ _)

/-- Total lost mass over the cell, *with* all neighbourhood multiplicities. -/
theorem SmallCell.lost_le (hw : SmallCell G d b w I ε) (hdeg : ∀ v, G.degree v ≤ d+1)
    (hH : 0 ≤ H) (hpt : ∀ j x z, greenJ G d j x z ≤ H / ((j:ℝ)+1)^2)
    (ha : 0 < a) (x : V) :
    ∑ i ∈ I, ∑ z ∈ nbAt G w i,
      (green G d x z - greenLe G d (captureRadius d b H a) x z) ≤ ε + a/4 := by
  obtain ⟨c, hcard, hfar⟩ := hw x
  let R := captureRadius d b H a
  let f (z : V) := green G d x z - greenLe G d R x z
  let r := H / ((R:ℝ)+1)
  have hr : 0 ≤ r := by unfold r; positivity
  have hnear : ∀ i, ∑ z ∈ nbAt G w i, f z ≤ ((d:ℝ)+2) * r := by
    intro i
    calc
      _ ≤ ∑ _z ∈ nbAt G w i, r := sum_le_sum fun z _ => green_endpoint_tail hH hpt R x z
      _ = (nbAt G w i).card * r := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_nbAt_le hdeg w i) hr
  rw [← sum_filter_add_sum_filter_not I (fun i => Far b c i)]
  refine add_le_add (le_trans ?_ hfar) ?_
  · exact sum_le_sum fun i _ => sum_le_sum fun z _ =>
      sub_le_self _ (greenS_nonneg _ _ _)
  · let D := I.filter (fun i => ¬Far b c i)
    calc
      _ ≤ ∑ _i ∈ D, ((d:ℝ)+2) * r := sum_le_sum fun i _ => hnear i
      _ = D.card * (((d:ℝ)+2) * r) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (2*(b:ℝ)+1) * (((d:ℝ)+2) * r) :=
        mul_le_mul_of_nonneg_right (by unfold D; exact_mod_cast hcard) (by positivity)
      _ ≤ _ := radius_bound ha d b H

/-- (G5) consequent for an indexed family: repeated labels are retained. -/
theorem SmallCell.capture_indexed (hw : SmallCell G d b w I ε)
    (hdeg : ∀ v, G.degree v ≤ d+1) (hH : 0 ≤ H)
    (hpt : ∀ j x z, greenJ G d j x z ≤ H / ((j:ℝ)+1)^2)
    (hε : 0 < ε) (ha : 4*ε < a) (hJ : J ⊆ I)
    (hbig : a ≤ ∑ i ∈ J, greenN G d y (nbAt G w i)) :
    a/2 ≤ ∑ i ∈ J, ∑ z ∈ nbAt G w i, greenLe G d (captureRadius d b H a) y z := by
  have hg := hw.lost_le hdeg hH hpt (show 0 < a by linarith) y
  have hl : ∑ i ∈ J, ∑ z ∈ nbAt G w i,
      (green G d y z - greenLe G d (captureRadius d b H a) y z) ≤ ε + a/4 := by
    refine le_trans ?_ hg
    exact sum_le_sum_of_subset_of_nonneg hJ fun i _ _ => sum_nonneg fun z _ =>
      lost_nonneg G d (captureRadius d b H a) y z
  simp only [sum_sub_distrib] at hl
  unfold greenN at hbig
  linarith only [hl, ha, hbig]

private lemma sum_on_union (f : V → ℝ) (hf : ∀ z, 0 ≤ f z) (N : ℕ → Finset V)
    (I : Finset ℕ) : ∑ z ∈ I.biUnion N, f z ≤ ∑ i ∈ I, ∑ z ∈ N i, f z := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [biUnion_insert, sum_insert hi]
    refine le_trans ?_ (add_le_add le_rfl ih)
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun z _ => hf z)

/-- (G5) consequent for the *union* of neighbourhoods, even for a
subset S of that union. Take S = ⋃ i ∈ J, N_i for any J ⊆ I. -/
theorem SmallCell.capture (hw : SmallCell G d b w I ε)
    (hdeg : ∀ v, G.degree v ≤ d+1) (hH : 0 ≤ H)
    (hpt : ∀ j x z, greenJ G d j x z ≤ H / ((j:ℝ)+1)^2)
    (hε : 0 < ε) (ha : 4*ε < a) {S : Finset V}
    (hS : S ⊆ I.biUnion (nbAt G w)) (hbig : a ≤ greenN G d y S) :
    a/2 ≤ ∑ z ∈ S, greenLe G d (captureRadius d b H a) y z := by
  let R := captureRadius d b H a
  have hl : ∑ z ∈ S, (green G d y z - greenLe G d R y z) ≤ ε + a/4 := by
    refine (sum_le_sum_of_subset_of_nonneg hS (fun z _ _ => lost_nonneg G d R y z)).trans ?_
    exact (sum_on_union _ (lost_nonneg G d R y) (nbAt G w) I).trans
      (hw.lost_le hdeg hH hpt (show 0 < a by linarith) y)
  rw [sum_sub_distrib] at hl
  unfold greenN at hbig
  change a/2 ≤ ∑ z ∈ S, greenLe G d R y z
  linarith only [hl, ha, hbig]

/-- A subset of the union of the children's labels is controlled by
the indexed sum; a label need not be uniquely attributable to a child. -/
theorem greenN_le_indexed {S : Finset V} (hS : S ⊆ J.biUnion (nbAt G w)) (x : V) (d : ℕ) :
    greenN G d x S ≤ ∑ i ∈ J, greenN G d x (nbAt G w i) :=
  (sum_le_sum_of_subset_of_nonneg hS (fun z _ _ => green_nonneg (G := G) (d := d) x z)).trans
    (sum_on_union (green G d x) (green_nonneg x) (nbAt G w) J)

/-- The zero-length path has mass one. Thus with a threshold at
most one there is no target hit before crossing; at a restart, use
the same statement with the initial far mass ≤ ε < 1. -/
theorem no_hit_of_greenN_lt_one {S : Finset V} {x : V} (h : greenN G d x S < 1) :
    x ∉ S := by
  intro hx
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨x⟩
  have h0 : greenJ G d 0 x x = 1 := by
    rw [greenJ, spaths, ext_zero, sum_singleton, pow_zero, inv_one]
    exact if_pos (show [x].head? = some x from rfl)
  apply (not_le_of_gt h)
  calc
    1 = greenJ G d 0 x x := h0.symm
    _ ≤ green G d x x := single_le_sum (fun j _ => greenJ_nonneg j x x) (mem_range.2 hn)
    _ ≤ greenN G d x S := single_le_sum (fun z _ => green_nonneg x z) hx

/-- Charge a stopped event to the occupation of any detecting function.
No assumption on the validity of the earlier chart enters the bare law. -/
private lemma charge_to_occupations (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d+1)
    {x : V} {p : List V} (hq : x :: p ∈ SP G) (f : V → ℝ) (hf : ∀ z, 0 ≤ f z)
    (E : List V → Prop) [DecidablePred E] {r : ℝ}
    (hE : ∀ l, E l → ∃ z ∈ word (x :: p) l, r ≤ f z) :
    r * runProb G d (x :: p) E ≤ ∑ z, green G d x z * f z := by
  refine le_trans ?_ (ScoreExpectation.runSum_le_green hd hq f hf)
  rw [← ScoreExpectation.runExp_score_eq_runSum hq]
  unfold runProb runExp
  rw [mul_sum]
  refine sum_le_sum fun t _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun l hl => ?_
  have hweight := PreSlot.stopW_nonneg_of_ext hd hdeg hq hl
  have hpos : ∀ u ∈ ((word (x :: p) l).reverse.map f), 0 ≤ u := by
    intro u hu
    obtain ⟨z, -, rfl⟩ := List.mem_map.mp hu
    exact hf z
  by_cases he : E l
  · rw [if_pos he, mul_comm r]
    obtain ⟨z, hz, hr⟩ := hE l he
    exact mul_le_mul_of_nonneg_left (hr.trans (List.single_le_sum hpos _
      (List.mem_map_of_mem (List.mem_reverse.mpr hz)))) hweight
  · rw [if_neg he, mul_zero]
    exact mul_nonneg hweight (List.sum_nonneg hpos)

/-- For G(y,N_J) initially small, every event requiring another
crossing on J has probability at most 2(R+1)βε/a. This is uniform over
all prior legal raw histories, including loose starts. -/
theorem SmallCell.crossing_le (hw : SmallCell G d b w I ε)
    (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d+1) (hH : 0 ≤ H)
    (hpt : ∀ j x z, greenJ G d j x z ≤ H / ((j:ℝ)+1)^2)
    {β : ℝ} (hβ : ∀ u, ∑ v, green G d u v ^ 2 ≤ β)
    (hε : 0 < ε) (ha : 4*ε < a) (hJ : J ⊆ I)
    {x : V} {p : List V} (hq : x :: p ∈ SP G)
    (hstart : ∑ i ∈ J, greenN G d x (nbAt G w i) ≤ ε)
    (E : List V → Prop) [DecidablePred E]
    (hE : ∀ l, E l → ∃ z ∈ word (x :: p) l, a ≤ ∑ i ∈ J, greenN G d z (nbAt G w i)) :
    runProb G d (x :: p) E ≤ 2 * ((captureRadius d b H a:ℝ)+1) * β * ε / a := by
  let R := captureRadius d b H a
  let f (z : V) := ∑ i ∈ J, ∑ u ∈ nbAt G w i, greenLe G d R z u
  have hf : ∀ z, 0 ≤ f z := fun _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => greenS_nonneg _ _ _
  have hit : ∀ l, E l → ∃ z ∈ word (x :: p) l, a/2 ≤ f z := by
    intro l hl
    obtain ⟨z, hz, h⟩ := hE l hl
    exact ⟨z, hz, hw.capture_indexed hdeg hH hpt hε ha hJ h⟩
  have hβ0 : 0 ≤ β := (sum_nonneg fun _ _ => sq_nonneg _).trans (hβ x)
  have hcut : (a/2) * runProb G d (x :: p) E ≤ ((R:ℝ)+1) * β * ε := by
    calc
      _ ≤ ∑ z, green G d x z * f z := charge_to_occupations hd hdeg hq f hf E hit
      _ ≤ ((R:ℝ)+1)*β * ∑ i ∈ J, greenN G d x (nbAt G w i) := by
        unfold f greenN
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_le_sum fun i _ => ?_
        rw [sum_comm]
        exact sum_le_sum fun u _ => G3_conv hβ R x u
      _ ≤ _ := mul_le_mul_of_nonneg_left hstart (by positivity)
  apply (le_div_iff₀ (by linarith : 0 < a)).2
  change _ ≤ 2 * ((R:ℝ)+1) * β * ε
  linarith only [hcut]

/-- The two Green coefficients depend only on d. -/
def captureM (d : ℕ) : ℝ := 3 * exp 12 * (1 + 2 / (1 / (16 * (4 * (d:ℝ) + 5))))
def captureH (d : ℕ) : ℝ := g1Const d (captureM d) 242

/-- Actual D.2 restart estimate for the bare law. One centre at x
pays for either or both restarted subintervals: an event may detect a
large Green sum on *any* subset of the far neighbourhood union, even
when that subset depends on the continuation. No conditional law on a
particular endpoint or successful suffix is used. -/
theorem SmallCell.restart (hw : SmallCell G d b w I ε)
    (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d+1)
    (hε : 0 < ε) (ha : 4*ε < a) (x : V) :
    ∃ c, (I.filter (fun i => ¬Far b c i)).card ≤ 2*b+1 ∧
      (∑ i ∈ I.filter (fun i => Far b c i), greenN G d x (nbAt G w i)) ≤ ε ∧
      ∀ (p : List V), x :: p ∈ SP G →
      ∀ (E : List V → Prop) [DecidablePred E],
        (∀ l, E l → ∃ z ∈ word (x :: p) l,
          ∃ S ⊆ (I.filter (fun i => Far b c i)).biUnion (nbAt G w), a ≤ greenN G d z S) →
        runProb G d (x :: p) E ≤
          2 * ((captureRadius d b (captureH d) a:ℝ)+1) *
            (2 * (captureM d)^2 * ((d:ℝ)+2) * log (2*Fintype.card V)) * ε / a := by
  obtain ⟨c, hcard, hstart⟩ := hw x
  refine ⟨c, hcard, hstart, ?_⟩
  intro p hq E _ hE
  have hH : 0 ≤ captureH d := by unfold captureH captureM g1Const; positivity
  obtain ⟨hpt, hβ⟩ := (Visits.G1_unconditional hd hdeg).2
  refine hw.crossing_le (by omega : 1 ≤ d) hdeg hH hpt hβ hε ha
    (filter_subset _ _) hq hstart E ?_
  intro l hl
  obtain ⟨z, hz, S, hS, h⟩ := hE l hl
  exact ⟨z, hz, h.trans (greenN_le_indexed hS z d)⟩

end CriticalCounting.HardCore.Geometry
