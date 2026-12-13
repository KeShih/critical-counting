import CriticalCounting.HardCore.Walk.PairSplit
import CriticalCounting.HardCore.Geometry.Score
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# First-repeat coding of rooted cycle occupation (Appendix C.2)

Paths are stored with the most recent vertex first. The mass of all
nonbacktracking first-repeat words is at most (d+1)/d. If a rooted
oriented cycle meets the path away from its terminal vertex, keep a
shortest arc to such a meeting and charge the complementary arm to the
endpoint estimate. This is a deterministic alternative to a walk on a
regular completion and a coupling at successive jumps.

Integration notes (review). Scope: Appendix C.2, 'An additive score', in Green form. `additiveScore_of_heat` proves the existing Prop `Geometry.AdditiveScore G d C` (Σ_z G(x,z)c_j(z) ≤ C for every j and every x) for every finite simple graph of maximum degree ≤ d+1 with d ≥ 2, with C = (d+1)/(d−1)·(d+1)/d·(1+16H)/2 (= `ScoreMoment.cycleCoef d H`). The single analytic hypothesis is H ≥ 0 and the pointwise middle conjunct of (G1), greenJ G d k u v ≤ H/(k+1)² for all k, u, v. Despite the name, this is not the operator Prop `Walk.HeatBound`. d ≥ 2 enters only in `reduce_to_anchors` ((d−1)T ≤ (d+1)A). `Visits.G1_unconditional` (second conjunct, H = g1Const d (3e¹²(1+32(4d+5))) 242) supplies the hypothesis, so AdditiveScore G d C_d holds unconditionally for d ≥ 2, with C_d depending only on d. That composition is used inline in `ScoreExpectation.additiveScoreClaim_of_heat`, `SpineScore.spineScoreClaim_of_heat` and `Walk.bare_score_claims`, but it is not stated as a standalone per-graph lemma. With `Geometry.green_cs_le` it gives sup_x (Gc)(x) ≤ 2C_d log(2n). This closes the open item 'the additive score is an unproved Prop' recorded in `Geometry/Score.lean` and in the notes of `Walk/PairSplit.lean`. The proof is not the paper's: it uses no regular completion, no jump intervals and no orientation coupling. Its ingredients are a first-repeat Kraft bound (`firstRepeats_mass_le`, mass ≤ (d+1)/d), a weighted cover of anchored stem/lap pairs by a first-repeat word, one short-arc index, one orientation bit and a complementary simple path priced by the pointwise bound (`anchors_le`), and a rerooting injection for non-anchored pairs. `cj_eq_lapBlock` identifies `Geometry.cj` with half the oriented lap mass. 'The exact additive score' in the docstring of `additiveScore_of_heat` means this Green form. The Green form dominates the paper's run form; the run form itself is `ScoreExpectation.additiveScoreClaim_of_heat`. Duplication: the private `weighted_cover` is another verbatim copy of the GreenCut/PairSplit helper. `lapBlock` duplicates `SP` filtered by `Geometry.cycCond` (bridged by `cj_eq_lapBlock`). The constant is written inline rather than as `cycleCoef`. No cost model is involved.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-cycle-score/fix1 (sha256 748bc169...); rechecked here.
-/

noncomputable section

open Finset
open scoped Classical

namespace CriticalCounting.HardCore.Walk.CycleCode

open PairSplit

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (d : ℕ)

/-- A child that closes a repeat but does not go back along the incoming edge. -/
def repeatKids : List V → Finset (List V)
  | [] => ∅
  | x :: T => ((G.neighborFinset x).filter fun z =>
      z ∈ x :: T ∧ T.head? ≠ some z).image fun z => z :: x :: T

/-- First repeat on step j+1. -/
def closeLayer (j : ℕ) (y : V) : Finset (List V) :=
  (spaths G j y).biUnion (repeatKids G)

/-- Every first-repeat word. The final, identically empty layer permits
a uniform summation without subtracting one from the vertex count. -/
def firstRepeats (y : V) : Finset (List V) :=
  (range (Fintype.card V + 1)).biUnion fun j => closeLayer G j y

variable {G d} {x y z : V} {j : ℕ} {p q W : List V}

private lemma layer_length (h : W ∈ closeLayer G j y) : W.length = j + 2 := by
  obtain ⟨p, hp, hw⟩ := mem_biUnion.1 h
  have hl := (mem_spaths.1 hp).1
  cases p with
  | nil => simp at hl
  | cons x T =>
    rw [repeatKids] at hw
    obtain ⟨v, _, rfl⟩ := mem_image.1 hw
    rw [List.length_cons, hl]

/-- Constructor for a collision at z, with the entire live path t retained. -/
theorem mem_firstRepeats_of_simple {t : List V} (hs : [y] <:+ t) (hn : t.Nodup)
    (hc : (z :: t).IsChain G.Adj) (hz : z ∈ t) (hnb : t.tail.head? ≠ some z) :
    z :: t ∈ firstRepeats G y := by
  cases t with
  | nil => simp at hz
  | cons x T =>
    have hncard := hn.length_le_card
    rw [List.length_cons] at hncard
    refine mem_biUnion.2 ⟨T.length, mem_range.2 (by omega),
      mem_biUnion.2 ⟨x :: T, mem_spaths.2 ⟨rfl, hs, hn, hc.tail⟩, ?_⟩⟩
    rw [repeatKids]
    exact mem_image.2 ⟨z, mem_filter.2 ⟨(G.mem_neighborFinset x z).2
      (List.isChain_cons_cons.1 hc).1.symm, hz, hnb⟩, rfl⟩

private lemma kids_le (x : V) (T : List V) :
    (repeatKids G (x :: T)).card + (step G (x :: T)).card ≤
      ((G.neighborFinset x).filter fun z => T.head? ≠ some z).card := by
  let A := (G.neighborFinset x).filter fun z => z ∈ x :: T ∧ T.head? ≠ some z
  let B := (G.neighborFinset x).filter fun z => z ∉ x :: T
  have hdis : Disjoint A B := by
    rw [Finset.disjoint_left]
    exact fun _ ha hb => (mem_filter.1 hb).2 (mem_filter.1 ha).2.1
  have hs : A ∪ B ⊆ (G.neighborFinset x).filter fun z => T.head? ≠ some z := by
    intro z h
    rcases mem_union.1 h with ha | hb
    · exact mem_filter.2 ⟨(mem_filter.1 ha).1, (mem_filter.1 ha).2.2⟩
    · obtain ⟨h1, h2⟩ := mem_filter.1 hb
      exact mem_filter.2 ⟨h1, fun e => h2 (List.mem_cons_of_mem _ (List.mem_of_head? e))⟩
  rw [repeatKids, step]
  exact le_trans (Nat.add_le_add card_image_le card_image_le)
    ((card_union_of_disjoint hdis).symm.le.trans (card_le_card hs))

private lemma live_kids_le (hdeg : ∀ v, G.degree v ≤ d + 1) (hp : p ∈ spaths G j y) :
    (repeatKids G p).card + (step G p).card ≤ if j = 0 then d+1 else d := by
  obtain ⟨hl, -, -, hc⟩ := mem_spaths.1 hp
  cases p with
  | nil => simp at hl
  | cons x T =>
    refine (kids_le x T).trans ?_
    split_ifs with hj
    · exact (card_filter_le _ _).trans ((G.card_neighborFinset_eq_degree x).le.trans (hdeg x))
    · cases T with
      | nil => simp at hl; omega
      | cons v S =>
        have hv : v ∈ G.neighborFinset x :=
          (G.mem_neighborFinset x v).2 (List.isChain_cons_cons.1 hc).1
        have hs : ((G.neighborFinset x).filter fun z => (v :: S).head? ≠ some z)
            ⊆ (G.neighborFinset x).erase v := by
          intro z hz
          obtain ⟨hz, hvz⟩ := mem_filter.1 hz
          exact mem_erase.2 ⟨fun e => hvz (by rw [e]; rfl), hz⟩
        apply (card_le_card hs).trans
        have he := card_erase_add_one hv
        rw [G.card_neighborFinset_eq_degree] at he
        have := hdeg x
        omega

private lemma layer_card (hdeg : ∀ v, G.degree v ≤ d + 1) (j : ℕ) (y : V) :
    (closeLayer G j y).card + (spaths G (j+1) y).card ≤
      (spaths G j y).card * (if j = 0 then d+1 else d) := by
  have h : spaths G (j+1) y = (spaths G j y).biUnion (step G) := rfl
  rw [closeLayer, h]
  refine (Nat.add_le_add card_biUnion_le card_biUnion_le).trans ?_
  rw [← sum_add_distrib]
  calc
    _ ≤ ∑ _p ∈ spaths G j y, (if j = 0 then d+1 else d) :=
      sum_le_sum fun _ hp => live_kids_le hdeg hp
    _ = _ := by rw [sum_const, smul_eq_mul]

private def liveMass (G : SimpleGraph V) [DecidableRel G.Adj] (d j : ℕ) (y : V) : ℝ :=
  (spaths G j y).card * ((d : ℝ) ^ j)⁻¹

private lemma layer_charge (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (j : ℕ) (y : V) :
    (∑ W ∈ closeLayer G j y, pathMass d W) + liveMass G d (j+1) y ≤
      if j = 0 then ((d : ℝ) + 1) / d else liveMass G d j y := by
  have hc : ((closeLayer G j y).card : ℝ) + (spaths G (j+1) y).card ≤
      (spaths G j y).card * (if j = 0 then (d : ℝ)+1 else d) := by
    have h := layer_card hdeg j y
    by_cases hj : j = 0 <;> simp [hj] at h ⊢ <;> exact_mod_cast h
  have he : (∑ W ∈ closeLayer G j y, pathMass d W) =
      (closeLayer G j y).card * ((d : ℝ) ^ (j+1))⁻¹ := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun _ hw => by
      simp only [pathMass, layer_length hw, show j+2-1=j+1 by omega]
  rw [he, liveMass, ← add_mul]
  refine le_trans (mul_le_mul_of_nonneg_right hc (by positivity)) ?_
  by_cases hj : j = 0
  · subst j
    simp [spaths, ext_zero, div_eq_mul_inv]
  · have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    simp only [if_neg hj, liveMass, pow_succ]
    apply le_of_eq
    field_simp

/-- First-repeat antichain bound, including all repeat lengths. -/
theorem firstRepeats_mass_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (y : V) :
    (∑ W ∈ firstRepeats G y, pathMass d W) ≤ ((d : ℝ)+1) / d := by
  have hi (m : ℕ) :
      (∑ j ∈ range (m+1), ∑ W ∈ closeLayer G j y, pathMass d W) +
        liveMass G d (m+1) y ≤ ((d : ℝ)+1) / d := by
    induction m with
    | zero => simpa using layer_charge hd hdeg 0 y
    | succ m ih =>
      rw [sum_range_succ, add_assoc]
      have hh := layer_charge hd hdeg (m+1) y
      rw [if_neg (Nat.succ_ne_zero _)] at hh
      linarith only [ih,hh]
  rw [firstRepeats, sum_biUnion]
  · have h0 : 0 ≤ liveMass G d (Fintype.card V+1) y := by unfold liveMass; positivity
    exact le_trans (le_add_of_nonneg_right h0) (hi (Fintype.card V))
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro W hi hj
    have h1 := layer_length hi
    have h2 := layer_length hj
    omega

variable (G d)

/-- Open laps in the actual length class [j,2j), with both orientations. -/
def lapBlock (j : ℕ) (x : V) : Finset (List V) :=
  (laps G x).filter fun L => j ≤ L.length ∧ L.length < 2 * j

/-- A simple stem from y and a lap rooted at its endpoint. -/
def sources (j : ℕ) (y : V) : Finset (List V × List V) :=
  univ.biUnion fun x => (capPaths G (Fintype.card V) y x).product (lapBlock G j x)

def charge (s : List V × List V) : ℝ := pathMass d s.1 * lapMass d s.2

/-- The previous vertex of the path is not one of the two cycle neighbors. -/
def anchored (s : List V × List V) : Prop :=
  s.1.tail.head? ≠ s.2.dropLast.head? ∧ s.1.tail.head? ≠ s.2.dropLast.getLast?

def anchors (j : ℕ) (y : V) : Finset (List V × List V) :=
  (sources G j y).filter anchored

variable {G d}

private lemma mem_sources {L : List V} :
    (p,L) ∈ sources G j y ↔ ∃ x, p ∈ capPaths G (Fintype.card V) y x ∧
      L ∈ lapBlock G j x := by simp [sources]

private lemma source_mass (j : ℕ) (y : V) :
    (∑ t ∈ sources G j y, charge d t) =
      ∑ x, green G d y x * ∑ L ∈ lapBlock G j x, lapMass d L := by
  rw [sources, sum_biUnion]
  · refine sum_congr rfl ?_
    intro x _
    rw [← greenCap_eq_green (R := Fintype.card V) (Nat.le_succ _) y x, greenCap_eq_sum]
    let S := capPaths G (Fintype.card V) y x
    let T := lapBlock G j x
    exact (sum_product' S T (fun p L => pathMass d p * lapMass d L)).trans
      (Finset.sum_mul_sum S T (pathMass d) (lapMass d)).symm
  · intro x _ z _ hxz
    rw [Function.onFun, Finset.disjoint_left]
    intro t hx hz
    exact hxz (Option.some.inj (((mem_capPaths.1 (mem_product.1 hx).1).2.2.2.2).symm.trans
      (mem_capPaths.1 (mem_product.1 hz).1).2.2.2.2))

/-- The paper's half-weight convention agrees with our oriented open laps. -/
theorem cj_eq_lapBlock (j : ℕ) (x : V) :
    Geometry.cj G d j x = (1 / 2) * ∑ L ∈ lapBlock G j x, lapMass d L := by
  have he : (Geometry.SP G).filter (Geometry.cycCond G j x) = lapBlock G j x := by
    ext L
    rw [mem_filter, Geometry.mem_SP, Geometry.cycCond, lapBlock, mem_filter,
      mem_laps, List.singleton_suffix_iff_getLast?_eq_some]
    cases L with
    | nil => simp
    | cons v L =>
      have hcl : Geometry.Closes G x (v :: L) ↔ G.Adj x v := by
        simp [Geometry.Closes, G.adj_comm]
      rw [hcl, List.isChain_cons_cons]
      simp only [ne_eq, List.cons_ne_nil, not_false_eq_true, true_and]
      tauto
  simp only [Geometry.cj, ← sum_filter, he, lapMass]

private def turn (f : Bool) (A : List V) : List V := if f then A.reverse else A

omit [Fintype V] [DecidableEq V] in
private lemma turn_turn (f : Bool) (A : List V) : turn f (turn f A) = A := by
  cases f <;> simp [turn]

omit [Fintype V] [DecidableEq V] in
private lemma turn_length (f : Bool) (A : List V) : (turn f A).length = A.length := by
  cases f <;> simp [turn]

private lemma turn_block (f : Bool) {A : List V} (hl : A ++ [x] ∈ lapBlock G j x) :
    turn f A ++ [x] ∈ lapBlock G j x := by
  cases f with
  | false => exact hl
  | true =>
    obtain ⟨h, h₁, h₂⟩ := mem_filter.1 hl
    obtain ⟨h₃, -, hn, hc⟩ := mem_laps.1 h
    change A.reverse ++ [x] ∈ lapBlock G j x
    refine mem_filter.2 ⟨mem_laps.2 ⟨by simpa using h₃, List.suffix_append _ _, ?_, ?_⟩,
      by simpa using h₁, by simpa using h₂⟩
    · have hh := List.nodup_reverse.2 (List.nodup_append_comm.1 hn)
      simpa using hh
    · have hrev : (x :: (A ++ [x])).reverse.IsChain G.Adj := by
        rw [List.isChain_reverse]
        exact hc.imp fun _ _ h => h.symm
      simpa only [List.reverse_cons, List.reverse_append, List.reverse_nil,
        List.cons_append, List.nil_append] using hrev

omit [Fintype V] in
private lemma closest_on_side {A T : List V} (h : ∃ z ∈ A, z ∈ T) :
    ∃ (z : V) (B U : List V), A = B ++ z :: U ∧ z ∈ T ∧ List.Disjoint U T := by
  induction A with
  | nil => simp at h
  | cons v A ih =>
    by_cases ht : ∃ z ∈ A, z ∈ T
    · obtain ⟨z, B, U, he, hz, hu⟩ := ih ht
      exact ⟨z, v :: B, U, congrArg (List.cons v) he, hz, hu⟩
    · refine ⟨v, [], A, rfl, ?_, fun z ha hb => ht ⟨z, ha, hb⟩⟩
      obtain ⟨z, hz, hm⟩ := h
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hm
      · exact (ht ⟨z, hz, hm⟩).elim

omit [Fintype V] in
/-- Choose a side with at least one hit in its short half, then move to
the first hit on that side. Tied shortest directions need no canonical order. -/
private lemma short_arc {M T : List V} (h : ∃ z ∈ M, z ∈ T) :
    ∃ (f : Bool) (z : V) (A B : List V), turn f M = B ++ z :: A ∧
      z ∈ T ∧ List.Disjoint A T ∧ A.length ≤ B.length := by
  have first : ∃ (f : Bool) (z : V) (A B : List V), turn f M = B ++ z :: A ∧
      z ∈ T ∧ A.length ≤ B.length := by
    obtain ⟨z, hz, ht⟩ := h
    obtain ⟨B, A, rfl⟩ := List.append_of_mem hz
    by_cases hle : A.length ≤ B.length
    · exact ⟨false, z, A, B, rfl, ht, hle⟩
    · exact ⟨true, z, B.reverse, A.reverse, by simp [turn], ht,
        by simp only [List.length_reverse]; omega⟩
  obtain ⟨f, v, A, B, he, hv, hlen⟩ := first
  obtain ⟨z, R, U, hh, hz, hd⟩ := closest_on_side
    (A := v :: A) (T := T) ⟨v, List.mem_cons_self, hv⟩
  refine ⟨f, z, U, B ++ R, ?_, hz, hd, ?_⟩
  · rw [he, hh, List.append_assoc]
  · have hn := congrArg List.length hh
    simp only [List.length_append, List.length_cons] at hn ⊢
    omega

omit [Fintype V] [DecidableEq V] in
private lemma no_reverse {A T : List V} (h : z ∉ A)
    (h₁ : A.length = 1 → z ≠ x) (h₀ : A = [] → T.head? ≠ some z) :
    (A ++ x :: T).tail.head? ≠ some z := by
  cases A with
  | nil => exact h₀ rfl
  | cons a A =>
    cases A with
    | nil => exact fun e => h₁ rfl (Option.some.inj e).symm
    | cons b A =>
      intro e
      have : b = z := Option.some.inj e
      exact h (List.mem_cons_of_mem _ (List.mem_cons.2 (Or.inl this.symm)))

omit [Fintype V] [DecidableEq V] in
private lemma take_mark (A T : List V) (x : V) :
    (A ++ x :: T).take (A.length+1) = A ++ [x] := by
  rw [List.take_append, List.take_of_length_le (by omega), show A.length+1-A.length = 1 by omega]
  rfl

/-- No other cycle vertex lies on the stem. The whole lap can be appended. -/
private lemma clean_word {A T : List V}
    (hp : x :: T ∈ capPaths G (Fintype.card V) y x)
    (hl : A ++ [x] ∈ lapBlock G j x) (hd : List.Disjoint A T) :
    x :: (A ++ x :: T) ∈ firstRepeats G y := by
  obtain ⟨-, hs, hn, hc, -⟩ := mem_capPaths.1 hp
  obtain ⟨h₃, -, hnd, hch⟩ := mem_laps.1 (mem_filter.1 hl).1
  have hx : x ∉ A := fun h => hnd.disjoint h List.mem_cons_self
  have hlen : 2 ≤ A.length := by
    simp only [List.length_append, List.length_cons, List.length_nil] at h₃
    omega
  refine mem_firstRepeats_of_simple (List.suffix_append_of_suffix hs) ?_ ?_
    (List.mem_append.2 (Or.inr List.mem_cons_self))
    (no_reverse hx (fun h => by omega) (fun h => by subst A; simp at hlen))
  · refine List.Nodup.append hnd.of_append_left hn ?_
    intro z ha hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact hx ha
    · exact hd ha hb
  · change ((x :: A) ++ x :: T).IsChain G.Adj
    exact List.isChain_split.2 ⟨hch, hc⟩

/-- If the short arc meets z in the earlier stem, it gives a first-repeat
word, and the complementary arm is an ordinary simple path from x to z. -/
private lemma hit_word {A B T : List V}
    (hp : x :: T ∈ capPaths G (Fintype.card V) y x)
    (hl : (B ++ z :: A) ++ [x] ∈ lapBlock G j x)
    (hin : T.head? ≠ (B ++ z :: A).getLast?)
    (hz : z ∈ T) (hd : List.Disjoint A T) :
    z :: (A ++ x :: T) ∈ firstRepeats G y ∧
      z :: (B.reverse ++ [x]) ∈ spaths G (B.length + 1) x := by
  obtain ⟨-, hs, hn, hc, -⟩ := mem_capPaths.1 hp
  obtain ⟨-, -, hnd, hch⟩ := mem_laps.1 (mem_filter.1 hl).1
  rw [List.append_assoc, List.cons_append] at hnd hch
  have ha : (A ++ [x]).Nodup := hnd.of_append_right.of_cons
  have hx : x ∉ A := fun h => ha.disjoint h List.mem_cons_self
  have hz' : z ∉ A := fun h => hd h hz
  have hne : z ≠ x := fun h => hn.notMem (h ▸ hz)
  have hback : A = [] → T.head? ≠ some z := by
    rintro rfl
    simpa using hin
  change ((x :: B) ++ z :: (A ++ [x])).IsChain G.Adj at hch
  obtain ⟨h1, h2⟩ := List.isChain_split.1 hch
  constructor
  · refine mem_firstRepeats_of_simple (List.suffix_append_of_suffix hs) ?_ ?_
      (List.mem_append.2 (Or.inr (List.mem_cons_of_mem _ hz))) (no_reverse hz' (fun _ => hne) hback)
    · refine List.Nodup.append ha.of_append_left hn ?_
      intro t ht hu
      rcases List.mem_cons.1 hu with rfl | hu
      · exact hx ht
      · exact hd ht hu
    · change ((z :: A) ++ x :: T).IsChain G.Adj
      exact List.isChain_split.2 ⟨h2, hc⟩
  · refine mem_spaths.2 ⟨by simp, ⟨z :: B.reverse, rfl⟩, ?_, ?_⟩
    · have hn' := (mem_laps.1 (mem_filter.1 (turn_block true hl)).1).2.2.1
      have ht : (A.reverse ++ z :: (B.reverse ++ [x])).Nodup := by
        simpa [turn] using hn'
      exact ht.of_append_right
    · have hrev : ((x :: B) ++ [z]).reverse.IsChain G.Adj := by
        rw [List.isChain_reverse]
        exact h1.imp fun _ _ h => h.symm
      simpa using hrev

variable (G d)

/-- Candidate complementary lengths, kept as integer tests even for odd j. -/
def longLengths (j : ℕ) := (range (2*j)).filter fun k => j ≤ 2*k

/-- Unrestricted complementary paths for a fixed first-repeat word and
a choice of short arc length i+1. The default y is never used by a witness. -/
def longPaths (j : ℕ) (y : V) (W : List V) (i : ℕ) : Finset (List V) :=
  (longLengths j).biUnion fun k =>
    (spaths G k ((W.drop (i+1)).headD y)).filter fun p => p.head? = some (W.headD y)

private abbrev Hit (V : Type*) := Σ _w : List V, Σ _i : ℕ, List V × Bool

private def hitTickets (G : SimpleGraph V) [DecidableRel G.Adj] (j : ℕ) (y : V) :
    Finset (Hit V) :=
  (firstRepeats G y).sigma fun W => (range j).sigma fun i =>
    (longPaths G j y W i).product univ

private def tickets (G : SimpleGraph V) [DecidableRel G.Adj] (j : ℕ) (y : V) :
    Finset (List V ⊕ Hit V) := (firstRepeats G y).disjSum (hitTickets G j y)

private def cleanDecode (y : V) (W : List V) : List V × List V :=
  let i := W.tail.idxOf (W.headD y)
  (W.tail.drop i, W.tail.take (i+1))

private def hitDecode (y : V) (t : Hit V) : List V × List V :=
  let W := t.1
  let i := t.2.1
  let p := W.drop (i+1)
  let P := t.2.2.1
  let L := P.tail.dropLast.reverse ++ W.take (i+1+1)
  (p, turn t.2.2.2 L.dropLast ++ [p.headD y])

private def decode (y : V) : List V ⊕ Hit V → List V × List V :=
  Sum.elim (cleanDecode y) (hitDecode y)

private def tMass (d : ℕ) : List V ⊕ Hit V → ℝ :=
  Sum.elim (pathMass d) fun t => pathMass d t.1 * pathMass d t.2.2.1

variable {G d}

omit [Fintype V] in
private lemma clean_decode (A T : List V) (h : x ∉ A) :
    cleanDecode y (x :: (A ++ x :: T)) = (x :: T, A ++ [x]) := by
  have hi : (A ++ x :: T).idxOf x = A.length := by
    rw [List.idxOf_append_of_notMem h, List.idxOf_cons_self, Nat.add_zero]
  change ((A ++ x :: T).drop ((A ++ x :: T).idxOf x),
    (A ++ x :: T).take ((A ++ x :: T).idxOf x + 1)) = _
  rw [hi, List.drop_left, take_mark]

omit [Fintype V] [DecidableEq V] in
private lemma hit_decode (A B M T : List V) (f : Bool) (he : turn f M = B ++ z :: A) :
    hitDecode y ⟨z :: (A ++ x :: T), A.length, z :: (B.reverse ++ [x]), f⟩ =
      (x :: T, M ++ [x]) := by
  have hrev : turn f (B ++ z :: A) = M := by rw [← he, turn_turn]
  have ht : (z :: (A ++ x :: T)).take (A.length + 1 + 1) =
      z :: (A ++ [x]) := by rw [List.take_succ_cons, take_mark]
  have hd : (z :: (A ++ x :: T)).drop (A.length+1) = x :: T := by
    rw [List.drop_succ_cons, List.drop_left]
  dsimp only [hitDecode]
  rw [hd, ht, List.tail_cons, List.dropLast_concat, List.reverse_reverse]
  rw [show B ++ z :: (A ++ [x]) = (B ++ z :: A) ++ [x] by simp,
    List.dropLast_concat, hrev]
  rfl

/-- Finite cover of every anchored stem/cycle pair by a first-repeat word
alone or a first-repeat word with a short arc index, long arm and sign. -/
private lemma encode_anchor {s : List V × List V} (hs : s ∈ anchors G j y) :
    ∃ t ∈ tickets G j y, decode y t = s ∧ charge d s = tMass d t := by
  rcases s with ⟨p,L⟩
  obtain ⟨hs, hA⟩ := mem_filter.1 hs
  obtain ⟨x, hp, hl⟩ := mem_sources.1 hs
  obtain ⟨T, rfl⟩ := List.head?_eq_some_iff.1 (mem_capPaths.1 hp).2.2.2.2
  obtain ⟨M, rfl⟩ := (mem_laps.1 (mem_filter.1 hl).1).2.1
  have hin : T.head? ≠ M.head? ∧ T.head? ≠ M.getLast? := by
    simpa only [anchored, List.tail_cons, List.dropLast_concat] using hA
  by_cases hmeet : ∃ z ∈ M, z ∈ T
  · obtain ⟨f, z, A, B, he, hz, hd, hle⟩ := short_arc hmeet
    have hf := turn_block f hl
    have hin' : T.head? ≠ (turn f M).getLast? := by
      cases f
      · exact hin.2
      · simpa [turn] using hin.1
    rw [he] at hf hin'
    obtain ⟨hw, hP⟩ := hit_word hp hf hin' hz hd
    have hj := (mem_filter.1 hf).2
    simp only [List.length_append, List.length_cons, List.length_nil] at hj
    have hpath : z :: (B.reverse ++ [x]) ∈ longPaths G j y (z :: (A ++ x :: T)) A.length := by
      refine mem_biUnion.2 ⟨B.length + 1,
        mem_filter.2 ⟨mem_range.2 (by omega), by omega⟩, mem_filter.2 ⟨?_, rfl⟩⟩
      rw [List.drop_succ_cons, List.drop_left]
      exact hP
    refine ⟨Sum.inr ⟨z :: (A ++ x :: T), A.length, z :: (B.reverse ++ [x]), f⟩,
      inr_mem_disjSum.2 (mem_sigma.2 ⟨hw, mem_sigma.2 ⟨mem_range.2 (by change A.length < j; omega),
        mem_product.2 ⟨hpath, mem_univ _⟩⟩⟩), hit_decode _ _ _ _ _ he, ?_⟩
    have hm : M.length = (B ++ z :: A).length := by rw [← he, turn_length]
    change pathMass d (x :: T) * lapMass d (M ++ [x]) =
      pathMass d (z :: (A ++ x :: T)) * pathMass d (z :: (B.reverse ++ [x]))
    simp only [pathMass, lapMass, ← mul_inv, ← pow_add]
    apply congrArg (fun k : ℕ => ((d : ℝ) ^ k)⁻¹)
    simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil] at hm ⊢
    omega
  · have hd : List.Disjoint M T := fun z hm ht => hmeet ⟨z, hm, ht⟩
    have hx : x ∉ M := fun h =>
      (mem_laps.1 (mem_filter.1 hl).1).2.2.1.disjoint h List.mem_cons_self
    refine ⟨Sum.inl (x :: (M ++ x :: T)), inl_mem_disjSum.2 (clean_word hp hl hd),
      clean_decode _ _ hx, ?_⟩
    change pathMass d (x :: T) * lapMass d (M ++ [x]) = pathMass d (x :: (M ++ x :: T))
    simp only [pathMass, lapMass, ← mul_inv, ← pow_add]
    apply congrArg (fun k : ℕ => ((d : ℝ) ^ k)⁻¹)
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

/-- A finite multiplicity-free cover: every source has some decoder preimage,
and each ticket decodes into only one source. -/
private lemma weighted_cover {α β : Type*} [DecidableEq α] (s : Finset α) (t : Finset β)
    (f : α → ℝ) (g : β → ℝ) (D : β → α) (hg : ∀ b, 0 ≤ g b)
    (h : ∀ a ∈ s, ∃ b ∈ t, D b = a ∧ f a = g b) :
    ∑ a ∈ s, f a ≤ ∑ b ∈ t, g b := by
  calc
    _ ≤ ∑ a ∈ s, ∑ b ∈ t, if D b = a then g b else 0 := by
      refine sum_le_sum ?_
      intro a ha
      obtain ⟨b, hb, hd, he⟩ := h a ha
      have hs := single_le_sum (s := t) (f := fun z => if D z = a then g z else 0)
        (fun z _ => by split_ifs; exact hg z; exact le_rfl) hb
      simpa only [hd, if_true, he] using hs
    _ = ∑ b ∈ t, ∑ a ∈ s, if D b = a then g b else 0 := sum_comm
    _ ≤ _ := by
      refine sum_le_sum ?_
      intro b _
      rw [Finset.sum_ite_eq s (D b) (fun _ => g b)]
      split_ifs
      · exact le_rfl
      · exact hg b


/-- The length test j≤2k<4j is deliberately not rounded down.
It holds for odd j as well. The j=0 window is empty. -/
private lemma long_mass {H : ℝ} (hH : 0 ≤ H)
    (heat : ∀ k u v, greenJ G d k u v ≤ H / ((k : ℝ)+1)^2)
    (j : ℕ) (y : V) (W : List V) (i : ℕ) :
    (∑ P ∈ longPaths G j y W i, pathMass d P) ≤ 8 * H / j := by
  by_cases hj : j = 0
  · subst j
    simp [longPaths, longLengths]
  have hj' : (0 : ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero hj
  rw [longPaths, sum_biUnion]
  · calc
      _ ≤ ∑ _k ∈ longLengths j, 4 * H / (j : ℝ)^2 := by
        refine sum_le_sum fun k hk => ?_
        have hkr : (j : ℝ) ≤ 2 * k := by exact_mod_cast (mem_filter.1 hk).2
        have hsq := pow_le_pow_left₀ hj'.le
          (show (j : ℝ) ≤ 2*((k : ℝ)+1) by linarith) 2
        refine le_trans ?_ ((heat k ((W.drop (i+1)).headD y) (W.headD y)).trans ?_)
        · rw [greenJ, ← sum_filter]
          refine le_of_eq (sum_congr rfl fun P hP => ?_)
          have hl := (mem_spaths.1 (mem_filter.1 hP).1).1
          simp only [pathMass, hl, Nat.add_sub_cancel]
        · rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith only [mul_le_mul_of_nonneg_left hsq hH]
      _ ≤ ((2*j : ℕ) : ℝ) * (4 * H / (j : ℝ)^2) := by
        rw [sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hc : (longLengths j).card ≤ 2*j :=
          (card_filter_le _ _).trans (card_range _).le
        exact_mod_cast hc
      _ = _ := by push_cast; field_simp; ring
  · intro k _ l _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hk hl
    have h1 := (mem_spaths.1 (mem_filter.1 hk).1).1
    have h2 := (mem_spaths.1 (mem_filter.1 hl).1).1
    omega

private lemma hit_mass {H : ℝ} (hH : 0 ≤ H)
    (heat : ∀ k u v, greenJ G d k u v ≤ H / ((k : ℝ)+1)^2)
    (j : ℕ) (y : V) :
    (∑ t ∈ hitTickets G j y, pathMass d t.1 * pathMass d t.2.2.1) ≤
      (∑ W ∈ firstRepeats G y, pathMass d W) * (16 * H) := by
  rw [hitTickets, sum_sigma, sum_mul]
  refine sum_le_sum fun W _ => ?_
  rw [sum_sigma]
  have hW : 0 ≤ pathMass d W := by unfold pathMass; positivity
  calc
    _ ≤ ∑ _i ∈ range j, pathMass d W * (2 * (8 * H / j)) := by
      refine sum_le_sum fun i _ => ?_
      change (∑ t ∈ (longPaths G j y W i).product (univ : Finset Bool),
        pathMass d W * pathMass d t.1) ≤ _
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ hW
      refine le_trans (sum_product' (longPaths G j y W i) (univ : Finset Bool)
        (fun P _ => pathMass d P)).le ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (long_mass hH heat j y W i) (by norm_num : (0:ℝ)≤2))
      rw [mul_sum]
      refine le_of_eq (sum_congr rfl fun P _ => ?_)
      simp
    _ ≤ _ := by
      rw [sum_const, card_range, nsmul_eq_mul]
      by_cases hj : j = 0
      · subst j
        simpa using (mul_nonneg hW (show 0 ≤ 16 * H by positivity))
      · have hpos : (0 : ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero hj
        apply le_of_eq
        field_simp
        ring

/-- The anchored part needs no regular completion, coupled jumps, or
conditioning: one first repeat, one orientation bit and one complementary arm. -/
theorem anchors_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {H : ℝ} (hH : 0 ≤ H) (heat : ∀ k u v, greenJ G d k u v ≤ H / ((k : ℝ)+1)^2)
    (j : ℕ) (y : V) :
    (∑ s ∈ anchors G j y, charge d s) ≤ (((d : ℝ)+1) / d) * (1+16*H) := by
  have hnn : ∀ t : List V ⊕ Hit V, 0 ≤ tMass d t := by
    intro t
    cases t with
    | inl W => change 0 ≤ pathMass d W; unfold pathMass; positivity
    | inr t => change 0 ≤ pathMass d t.1 * pathMass d t.2.2.1; unfold pathMass; positivity
  refine le_trans (weighted_cover (anchors G j y) (tickets G j y)
    (charge d) (tMass d) (decode y) hnn (fun _ hs => encode_anchor hs)) ?_
  rw [tickets, sum_disjSum]
  change (∑ W ∈ firstRepeats G y, pathMass d W) +
    (∑ t ∈ hitTickets G j y, pathMass d t.1 * pathMass d t.2.2.1) ≤ _
  refine le_trans (add_le_add le_rfl (hit_mass hH heat j y)) ?_
  simpa only [mul_add, mul_one] using mul_le_mul_of_nonneg_right
    (firstRepeats_mass_le hd hdeg y) (show 0 ≤ 1 + 16 * H by positivity)

/-! ### Rerooting a lap by one step

Deleting the last step of the stem multiplies its weight by d. If the old
step followed a lap edge a → x, the new stem cannot have arrived from x.
The signed side thus determines an injective code missing the opposite side.
-/

private def leftSide (s : List V × List V) : Prop :=
  s.1.tail.head? = s.2.dropLast.head?

private def rightSide (s : List V × List V) : Prop :=
  s.1.tail.head? = s.2.dropLast.getLast?

private def undoLeft (s : List V × List V) : List V × List V :=
  (s.2.dropLast.reverse.take 1 ++ s.1, s.2.reverse.take 1 ++ s.2.dropLast)

private def undoRight (s : List V × List V) : List V × List V :=
  (s.2.take 1 ++ s.1, s.2.tail ++ s.2.take 1)

private lemma stem_tail {a : V} {P : List V}
    (hp : x :: a :: P ∈ capPaths G (Fintype.card V) y x) :
    a :: P ∈ capPaths G (Fintype.card V) y a ∧ P.head? ≠ some x := by
  obtain ⟨hl, hs, hn, hc, -⟩ := mem_capPaths.1 hp
  refine ⟨mem_capPaths.2 ⟨?_, ?_, hn.of_cons, hc.tail, rfl⟩,
    fun e => hn.notMem (List.mem_cons_of_mem a (List.mem_of_head? e))⟩
  · rw [List.length_cons] at hl
    omega
  · rcases List.suffix_cons_iff.1 hs with he | he
    · simp at he
    · exact he

/-- Move one cycle edge between the beginning and the end. The inverse
moves in the other direction and uses precisely the same proof. -/
private lemma rotate_block {a : V} {A : List V} :
    (a :: A) ++ [x] ∈ lapBlock G j x ↔ (A ++ [x]) ++ [a] ∈ lapBlock G j a := by
  have hl : ((a :: A) ++ [x]).length = ((A ++ [x]) ++ [a]).length := by simp
  have hn : ((a :: A) ++ [x]).Nodup ↔ ((A ++ [x]) ++ [a]).Nodup := by
    exact List.nodup_append_comm (l₁ := [a]) (l₂ := A ++ [x])
  have hc : (x :: ((a :: A) ++ [x])).IsChain G.Adj ↔
      (a :: ((A ++ [x]) ++ [a])).IsChain G.Adj := by
    rw [List.append_assoc]
    change (x :: a :: (A ++ [x])).IsChain G.Adj ↔
      ((a :: A) ++ x :: [a]).IsChain G.Adj
    rw [List.isChain_cons_cons, List.isChain_split, List.isChain_cons_cons]
    exact ⟨fun ⟨hxa, hc⟩ => ⟨hc, hxa, List.isChain_singleton _⟩,
      fun ⟨hc, hxa, _⟩ => ⟨hxa, hc⟩⟩
  rw [lapBlock, lapBlock, mem_filter, mem_filter, mem_laps, mem_laps, hl, hn, hc]
  exact ⟨fun ⟨⟨h, _, h₁, h₂⟩, h₃⟩ => ⟨⟨h, List.suffix_append _ _, h₁, h₂⟩, h₃⟩,
    fun ⟨⟨h, _, h₁, h₂⟩, h₃⟩ => ⟨⟨h, List.suffix_append _ _, h₁, h₂⟩, h₃⟩⟩

omit [Fintype V] [DecidableEq V] in
private lemma charge_step (hd : 1 ≤ d) {a : V} {P L K : List V} (hl : L.length = K.length) :
    (d : ℝ) * charge d (x :: a :: P, L) = charge d (a :: P, K) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  change (d : ℝ) * (pathMass d (x :: a :: P) * lapMass d L) =
    pathMass d (a :: P) * lapMass d K
  rw [← mul_assoc, lapMass, lapMass, hl]
  congr 1
  simp only [pathMass, List.length_cons, Nat.add_sub_cancel, pow_succ]
  field_simp

private lemma side_form {s : List V × List V} (hs : s ∈ sources G j y) :
    ∃ (x : V) (T M : List V), s = (x :: T, M ++ [x]) ∧ M ≠ [] ∧
      x :: T ∈ capPaths G (Fintype.card V) y x ∧ M ++ [x] ∈ lapBlock G j x := by
  rcases s with ⟨p,L⟩
  obtain ⟨x, hp, hl⟩ := mem_sources.1 hs
  obtain ⟨T, rfl⟩ := List.head?_eq_some_iff.1 (mem_capPaths.1 hp).2.2.2.2
  obtain ⟨M, rfl⟩ := (mem_laps.1 (mem_filter.1 hl).1).2.1
  refine ⟨x,T,M,rfl,?_,hp,hl⟩
  rintro rfl
  have h := (mem_laps.1 (mem_filter.1 hl).1).1
  simp at h

private lemma peel_left (hd : 1 ≤ d) {s : List V × List V}
    (hs : s ∈ (sources G j y).filter leftSide) :
    ∃ t ∈ (sources G j y).filter (fun t => ¬rightSide t),
      undoLeft t = s ∧ (d : ℝ) * charge d s = charge d t := by
  obtain ⟨hs, hside⟩ := mem_filter.1 hs
  obtain ⟨x,T,M,rfl,hm,hp,hl⟩ := side_form hs
  obtain ⟨a,A,rfl⟩ := List.exists_cons_of_ne_nil hm
  have ha : T.head? = some a := by
    simpa only [leftSide, List.tail_cons, List.dropLast_concat, List.head?_cons] using hside
  obtain ⟨P,rfl⟩ := List.head?_eq_some_iff.1 ha
  obtain ⟨hp', hprev⟩ := stem_tail hp
  refine ⟨(a :: P, (A ++ [x]) ++ [a]), mem_filter.2 ⟨mem_sources.2
    ⟨a, hp', rotate_block.1 hl⟩, ?_⟩, ?_, charge_step hd (by simp)⟩
  · simpa only [rightSide, List.tail_cons, List.dropLast_concat,
        List.getLast?_append_cons, List.getLast?_singleton]
      using hprev
  · simp only [undoLeft, List.dropLast_concat, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.cons_append, List.nil_append, List.take_succ_cons, List.take_zero]

private lemma peel_right (hd : 1 ≤ d) {s : List V × List V}
    (hs : s ∈ (sources G j y).filter rightSide) :
    ∃ t ∈ (sources G j y).filter (fun t => ¬leftSide t),
      undoRight t = s ∧ (d : ℝ) * charge d s = charge d t := by
  obtain ⟨hs, hside⟩ := mem_filter.1 hs
  obtain ⟨x,T,M,rfl,hm,hp,hl⟩ := side_form hs
  obtain ⟨A,a,rfl⟩ : ∃ A a, M = A ++ [a] :=
    ⟨M.dropLast, M.getLast hm, (List.dropLast_concat_getLast hm).symm⟩
  have ha : T.head? = some a := by
    simpa only [rightSide, List.tail_cons, List.dropLast_concat,
        List.getLast?_append_cons, List.getLast?_singleton]
      using hside
  obtain ⟨P,rfl⟩ := List.head?_eq_some_iff.1 ha
  obtain ⟨hp', hprev⟩ := stem_tail hp
  refine ⟨(a :: P, (x :: A) ++ [a]), mem_filter.2 ⟨mem_sources.2
    ⟨a, hp', rotate_block.2 hl⟩, ?_⟩, ?_, charge_step hd (by simp)⟩
  · simpa only [leftSide, List.tail_cons, List.dropLast_concat, List.head?_cons] using hprev
  · rfl

/-- The two side loads satisfy dB₁+B₂≤T and dB₂+B₁≤T.
The bound T≤A+B₁+B₂ needs no assertion that the sides are disjoint. -/
theorem reduce_to_anchors (hd : 2 ≤ d) (j : ℕ) (y : V) :
    ((d:ℝ) - 1) * (∑ s ∈ sources G j y, charge d s) ≤
    ((d:ℝ) + 1) * (∑ s ∈ anchors G j y, charge d s) := by
  let S := sources G j y
  have hd' : 1 ≤ d := by omega
  have hnn : ∀ s : List V × List V, 0 ≤ charge d s := by
    intro s
    unfold charge pathMass lapMass
    positivity
  have left := weighted_cover (S.filter leftSide) (S.filter (fun s => ¬rightSide s))
    (fun s => (d:ℝ) * charge d s) (charge d) undoLeft hnn (fun _ hs => peel_left hd' hs)
  have right := weighted_cover (S.filter rightSide) (S.filter (fun s => ¬leftSide s))
    (fun s => (d:ℝ) * charge d s) (charge d) undoRight hnn (fun _ hs => peel_right hd' hs)
  rw [← mul_sum] at left right
  have hL := sum_filter_add_sum_filter_not S leftSide (charge d)
  have hR := sum_filter_add_sum_filter_not S rightSide (charge d)
  have hS : (∑ s ∈ S, charge d s) ≤ (∑ s ∈ anchors G j y, charge d s) +
      (∑ s ∈ S.filter leftSide, charge d s) + ∑ s ∈ S.filter rightSide, charge d s := by
    change _ ≤ (∑ s ∈ S.filter anchored, charge d s) + _ + _
    rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum ?_
    intro s _
    have hn := hnn s
    have ha : anchored s ↔ ¬ leftSide s ∧ ¬ rightSide s := Iff.rfl
    by_cases l : leftSide s <;> by_cases r : rightSide s <;> simp [ha,l,r,hn]
  change ((d:ℝ) - 1) * (∑ s ∈ S, charge d s) ≤ _
  linarith only [left, right, hL, hR, mul_le_mul_of_nonneg_left hS
    (show (0:ℝ) ≤ (d:ℝ) + 1 by positivity)]

/-- The exact additive score in Appendix C.2, with the owner's unoriented
normalization. The individual endpoint heat bound is the only analytic input. -/
theorem additiveScore_of_heat (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {H : ℝ} (hH : 0 ≤ H) (heat : ∀ k u v, greenJ G d k u v ≤ H / ((k : ℝ)+1)^2) :
    Geometry.AdditiveScore G d ((((d:ℝ)+1) / (d-1)) * (((d:ℝ)+1) / d) * (1+16*H) / 2) := by
  intro j y
  have ht := reduce_to_anchors (G := G) hd j y
  have ha := anchors_le (by omega : 1 ≤ d) hdeg hH heat j y
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hpos : (0:ℝ) < (d:ℝ)-1 := by linarith
  have hh : (∑ s ∈ sources G j y, charge d s) ≤
      (((d:ℝ)+1) / (d-1)) * (((d:ℝ)+1) / d) * (1+16*H) := by
    rw [mul_assoc, div_mul_eq_mul_div, le_div_iff₀ hpos, mul_comm _ ((d:ℝ)-1)]
    exact ht.trans (mul_le_mul_of_nonneg_left ha (by positivity))
  calc
    _ = (1 / 2) * ∑ s ∈ sources G j y, charge d s := by
      rw [source_mass, mul_sum]
      refine sum_congr rfl fun z _ => ?_
      rw [cj_eq_lapBlock, mul_left_comm]
    _ ≤ _ := by linarith only [hh]

end CriticalCounting.HardCore.Walk.CycleCode
