import CriticalCounting.HardCore.Walk.ScoreExpectation

/-!
# First entry of a spine into a ball (Appendix C.2)

For each site z, stop at the first visit within r of z, then append one
short simple continuation to z. Earlier vertices lie outside this ball,
so the concatenation is simple. First entries are prefix-free, so one
output cannot encode distinct first entries, regardless of the choice
among short continuations. This saves a possible spurious r+1 factor.

Integration notes (review). `spineScoreClaim_of_heat` proves the owner's `Geometry.SpineScoreClaim d` (Statements.lean) exactly as stated, for d >= 2, with C = 2*cycleCoef d H. Its only hypothesis is the uniform pointwise heat bound greenJ G d k u v <= H/(k+1)^2 on every finite graph of maximum degree <= d+1. `Walk/BareScoreClaims.bare_score_claims` discharges that bound with `Visits.G1_unconditional` (H = g1Const d M 242), so the claim holds for d >= 2 with C depending only on d. The spine R is `word q0 l`, the chronological positions X_0..X_{b*-1} of the final live word. The predecessor history before the tip of q0 is not part of R. The condition dist(z,R) <= r is expressed by a simple path of at most r edges (`ballW`), which is equivalent to graph distance. Sites are counted once. The proof differs from the paper's. The paper chooses a nearest spine point and a shortest path, sums conditional expectations geometrically over i <= r, and pays sites near the start directly. Here the run stops at its first visit within r of z, and each first entry maps injectively to an ambient simple path x -> z of length at most t + r. This gives E 1{z in ball} <= d^r G(x,z) (`ball_hit_le`, d >= 1), and hence E sum c <= d^r (Gc)(x) (`ball_score_le`), with no r+1 factor. The step (Gc)(x) <= 2*cycleCoef*log(2n) uses `green_cs_le` with the Green-form `CycleCode.additiveScore_of_heat`. The run-form `AdditiveScoreClaim` and the run-to-Green step noted in Statements.lean note (1) are not needed. Not covered: any tail bound. No Lean result consumes `SpineScoreClaim`: the B-sum claim, where the paper uses the spine estimate, is proved through `ScoreMoment.neighborhood_moment`. The handoff evidence is a one-file replay (Check.lean), not a Lake build.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-spine-score (sha256 8a020ed6...); rechecked here.
-/

noncomputable section

open Finset
open scoped Classical

namespace CriticalCounting.HardCore.Walk.SpineScore

open ScoreExpectation ScoreStopped ScoreMoment

variable {V : Type*} {q l a b : List V} {z x : V} {r d : ℕ}

private def stem (q l : List V) := (Geometry.word q l).reverse

private def touches (P : V → Prop) (w : List V) : Prop := ∃ v ∈ w, P v

private def entry (P : V → Prop) (w : List V) : Prop :=
  touches P w ∧ ¬ touches P w.tail

private def flag (P : V → Prop) (w : List V) : ℝ :=
  if touches P w then 1 else 0

private lemma flag_delta (P : V → Prop) (w : List V) :
    flag P w - flag P w.tail = if entry P w then 1 else 0 := by
  by_cases hh : touches P w.tail
  · have ht : touches P w := by
      obtain ⟨v,hv,hpv⟩ := hh
      exact ⟨v, (List.tail_suffix w).subset hv, hpv⟩
    simp [flag, entry, hh, ht]
  · simp [flag, entry, hh]

private lemma stem_tail_cons (hlen : q.length ≤ l.length) (v : V) :
    (stem q (v :: l)).tail = stem q l := by
  simp only [stem, Geometry.word, List.reverse_reverse, List.length_cons,
    show l.length + 1 - q.length = l.length - q.length + 1 by omega,
    List.take_succ_cons, List.tail_cons]

/-- First entries form an antichain for chronological extension. -/
private lemma entry_unique {P : V → Prop} (ha : entry P a) (hb : entry P b)
    (hs : a <:+ b) : a = b := by
  obtain ⟨u,rfl⟩ := hs
  cases u with
  | nil => rfl
  | cons v u =>
    obtain ⟨y,hy,hpy⟩ := ha.1
    exact (hb.2 ⟨y, List.mem_append_right u hy, hpy⟩).elim

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def entries (G : SimpleGraph V) [DecidableRel G.Adj] (q : List V) (P : V → Prop) :=
  ((range (Fintype.card V)).biUnion fun t => ext G t q).filter fun l => entry P (stem q l)

/-- Stopped probability of at least one hit, expressed as the sum of
live masses on first hits; this also covers a hit at time zero. -/
private theorem first_mass (d : ℕ) (hq : q ∈ Geometry.SP G) (P : V → Prop) :
    Geometry.runExp G d q (fun l => flag P (stem q l)) =
      ∑ l ∈ entries G q P, Geometry.runW d q l := by
  let S (t : ℕ) := ∑ l ∈ ext G t q, Geometry.runW d q l * flag P (stem q l).tail
  have hs (t : ℕ) : S (t + 1) =
      ∑ l ∈ ext G t q, Geometry.runW d q l * ((step G l).card / Geometry.slots d l) *
        flag P (stem q l) := by
    unfold S
    rw [ext_succ, sum_biUnion (step_pairwiseDisjoint _)]
    refine sum_congr rfl fun l hl => ?_
    have hlen := Geometry.length_le_of_mem_ext hl
    calc
      _ = ∑ _l' ∈ step G l, Geometry.runW d q l * (Geometry.slots d l)⁻¹ *
          flag P (stem q l) := by
            refine sum_congr rfl fun l' hl' => ?_
            obtain ⟨-, -, v, -, -, -, rfl⟩ := mem_step.1 hl'
            rw [Geometry.runW_cons hlen, stem_tail_cons hlen]
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
  have hm (t : ℕ) : ∑ l ∈ ext G t q,
      Geometry.stopW G d q l * flag P (stem q l) =
      (∑ l ∈ ext G t q, if entry P (stem q l) then Geometry.runW d q l else 0) +
        (S t - S (t+1)) := by
    rw [hs t]
    unfold S
    rw [← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    have hdif : (if entry P (stem q l) then Geometry.runW d q l else 0) =
        Geometry.runW d q l * (flag P (stem q l) - flag P (stem q l).tail) := by
      rw [flag_delta]; split_ifs <;> ring
    rw [hdif, Geometry.stopW]
    ring
  have h0 : S 0 = 0 := by
    have he : (stem q q).tail = [] := by cases q <;> simp [stem, Geometry.word]
    simp [S, ext_zero, he, flag, touches]
  have hn : S (Fintype.card V) = 0 := by
    refine sum_eq_zero fun l hl => ?_
    obtain ⟨hne,hn,hc⟩ := Geometry.mem_SP.1 hq
    obtain ⟨hlength,-,hnd,-⟩ := (mem_ext hne hn hc).1 hl
    have := hnd.length_le_card
    have := List.length_pos_of_ne_nil hne
    omega
  have hpw : Set.PairwiseDisjoint (↑(range (Fintype.card V)) : Set ℕ)
      (fun t => ext G t q) := by
    intro i _ j _ hne
    rw [Function.onFun, disjoint_left]
    intro l hi hj
    have := length_of_mem_ext hi
    have := length_of_mem_ext hj
    omega
  unfold Geometry.runExp entries
  rw [sum_congr rfl fun t _ => hm t, sum_add_distrib, sum_range_sub' S, h0, hn,
    sub_zero, add_zero, sum_filter, sum_biUnion hpw]

/-- A witness of proximity has exactly the orientation used in ballW. -/
private def near (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (z y : V) : Prop :=
  ∃ l ∈ Geometry.SP G, l.getLast? = some y ∧ l.head? = some z ∧ l.length ≤ r + 1

private lemma near_of_mem (hl : l ∈ Geometry.SP G) (hh : l.head? = some z)
    (hr : l.length ≤ r + 1) {y : V} (hy : y ∈ l) : near G r z y := by
  have hi := List.idxOf_lt_length_of_mem hy
  obtain ⟨-, hp, -, -, hlast, hhead, -, hlen, -, -⟩ :=
    Geometry.split_spec (d := 1) hl hi
  refine ⟨_, hp, ?_, hhead.trans hh, by omega⟩
  rw [hlast, List.getElem?_eq_getElem hi, List.getElem_idxOf]

/-- Extend a first hit to the target. The extension need not be a shortest
path, only simple and short. It is allowed to use an older predecessor
vertex since the output represents an ambient path from the current start. -/
private lemma complete_entry (ha : a ∈ Geometry.SP G) (hx : a.getLast? = some x)
    (he : entry (near G r z) a) :
    ∃ u ∈ Geometry.SP G, u.getLast? = some x ∧ u.head? = some z ∧
      a <:+ u ∧ u.length ≤ a.length + r := by
  obtain ⟨y,p,rfl⟩ := List.exists_cons_of_ne_nil (Geometry.ne_nil_of_mem_SP ha)
  have hy : near G r z y := by
    obtain ⟨v,hv,hvP⟩ := he.1
    rcases List.mem_cons.1 hv with h | h
    · exact h ▸ hvP
    · exact (he.2 ⟨v,h,hvP⟩).elim
  obtain ⟨w,hw,hwlast,hhead,hr⟩ := hy
  obtain ⟨u,rfl⟩ := List.singleton_suffix_iff_getLast?_eq_some.2 hwlast
  have hs := List.suffix_append u (y :: p)
  refine ⟨u ++ y :: p, ?_, ?_, ?_, hs, ?_⟩
  · obtain ⟨-, hnd, hc⟩ := Geometry.mem_SP.1 ha
    obtain ⟨-, hund, huc⟩ := Geometry.mem_SP.1 hw
    obtain ⟨hnu, -, hdis⟩ := List.nodup_append.1 hund
    refine Geometry.mem_SP.2 ⟨by simp, ?_, List.isChain_split.2 ⟨huc,hc⟩⟩
    refine List.nodup_append.2 ⟨hnu, hnd, fun v hv v' hv' hvv => ?_⟩
    subst v'
    rcases List.mem_cons.1 hv' with h | h
    · exact hdis v hv v (by simp [h]) rfl
    · exact he.2 ⟨v,h,near_of_mem hw hhead hr (List.mem_append_left _ hv)⟩
  · exact List.singleton_suffix_iff_getLast?_eq_some.1
      ((List.singleton_suffix_iff_getLast?_eq_some.2 hx).trans hs)
  · simpa only [List.head?_append, List.head?_cons] using hhead
  · simp only [List.length_append, List.length_singleton] at hr ⊢
    omega

private lemma entry_data {p : List V} (hq : x :: p ∈ Geometry.SP G)
    (hl : l ∈ entries G (x :: p) (near G r z)) :
    entry (near G r z) (stem (x :: p) l) ∧
      stem (x :: p) l ++ p = l ∧
      ∃ t, l ∈ ext G t (x :: p) ∧ (stem (x :: p) l).length = t + 1 ∧
        stem (x :: p) l ∈ Geometry.SP G ∧ (stem (x :: p) l).getLast? = some x := by
  obtain ⟨ht, he⟩ := mem_filter.1 hl
  obtain ⟨t,-,hl⟩ := mem_biUnion.1 ht
  obtain ⟨hpath,hrec⟩ := stem_of_ext hq hl
  obtain ⟨hs,hlen,hx⟩ := Geometry.mem_spaths_iff_SP.1 hpath
  exact ⟨he,hrec,t,hl,hlen,hs,hx⟩

/-- A fixed site's ball is hit with probability at most d^r G(x,z).
The injection is over all lengths at once, not one independent sum for
each possible distance. -/
theorem ball_hit_le (hd : 1 ≤ d) {p : List V} (hq : x :: p ∈ Geometry.SP G) (r : ℕ) (z : V) :
    Geometry.runExp G d (x :: p)
      (fun l => if z ∈ Geometry.ballW G r (Geometry.word (x :: p) l) then 1 else 0) ≤
      (d:ℝ)^r * green G d x z := by
  have hflag (l : List V) : (if z ∈ Geometry.ballW G r (Geometry.word (x :: p) l)
      then (1:ℝ) else 0) = flag (near G r z) (stem (x :: p) l) := by
    simp [flag, touches, near, stem, Geometry.ballW]
  simp only [hflag]
  rw [first_mass d hq, Geometry.green_eq_sum_SP, ← sum_filter, mul_sum]
  let E := entries G (x :: p) (near G r z)
  have hc (l : List V) (hl : l ∈ E) :
      ∃ u ∈ Geometry.SP G, u.getLast? = some x ∧ u.head? = some z ∧
        stem (x :: p) l <:+ u ∧ u.length ≤ (stem (x :: p) l).length + r := by
    obtain ⟨he, -, _, -, -, hs, hx⟩ := entry_data hq hl
    exact complete_entry hs hx he
  let φ (l : List V) := if hl : l ∈ E then (hc l hl).choose else []
  have hφ (l : List V) (hl : l ∈ E) :
      φ l ∈ Geometry.SP G ∧ (φ l).getLast? = some x ∧ (φ l).head? = some z ∧
        stem (x :: p) l <:+ φ l ∧ (φ l).length ≤ (stem (x :: p) l).length + r := by
    unfold φ
    rw [dif_pos hl]
    exact (hc l hl).choose_spec
  refine Geometry.sum_le_sum_of_injOn' φ ?_ ?_ ?_ ?_
  · intro l hl l' hl' heq
    obtain ⟨ha,hrec,-⟩ := entry_data hq hl
    obtain ⟨hb,hrec',-⟩ := entry_data hq hl'
    have hs := (hφ l hl).2.2.2.1
    rw [heq] at hs
    have hsame : stem (x :: p) l = stem (x :: p) l' := by
      rcases List.suffix_or_suffix_of_suffix hs (hφ l' hl').2.2.2.1 with h | h
      · exact entry_unique ha hb h
      · exact (entry_unique hb ha h).symm
    exact hrec.symm.trans ((congrArg (fun w : List V => w ++ p) hsame).trans hrec')
  · intro l hl
    obtain ⟨hs,hx,hz,-⟩ := hφ l hl
    exact mem_filter.2 ⟨hs,hx,hz⟩
  · intro l hl
    obtain ⟨-, -, t, ht, hlen, -, -⟩ := entry_data hq hl
    have hle := (hφ l hl).2.2.2.2
    have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
    have hd0 : (0:ℝ) < d := by linarith
    refine (runW_le hd ht).trans ?_
    rw [Geometry.wt]
    calc
      _ = (d:ℝ)^r * ((d:ℝ)^(t+r))⁻¹ := by rw [pow_add]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (inv_anti₀ (by positivity) (pow_le_pow_right₀ hd' (by omega))) (by positivity)
  · intro l _
    exact mul_nonneg (by positivity) (Geometry.wt_nonneg _ _)

/-- The expected weighted score on sites within r of the *set* of
visited sites, with no multiplicities and no cut-level loss. -/
theorem ball_score_le (hd : 1 ≤ d) {p : List V} (hq : x :: p ∈ Geometry.SP G)
    (r : ℕ) (f : V → ℝ) (hf : ∀ z, 0 ≤ f z) :
    Geometry.runExp G d (x :: p)
      (fun l => ∑ z ∈ Geometry.ballW G r (Geometry.word (x :: p) l), f z) ≤
      (d:ℝ)^r * ∑ z, green G d x z * f z := by
  let F (z : V) (l : List V) : ℝ :=
    if z ∈ Geometry.ballW G r (Geometry.word (x :: p) l) then 1 else 0
  have he (l : List V) : ∑ z ∈ Geometry.ballW G r (Geometry.word (x :: p) l), f z =
      ∑ z, F z l * f z := by
    let B := Geometry.ballW G r (Geometry.word (x :: p) l)
    have hB : (univ.filter fun z => z ∈ B) = B := by ext; simp
    calc
      _ = ∑ z ∈ univ.filter (fun z => z ∈ B), f z := by rw [hB]
      _ = _ := by
        rw [sum_filter]
        exact sum_congr rfl fun z _ => by simp [F, B, ite_mul]
  calc
    _ = ∑ z, Geometry.runExp G d (x :: p) (F z) * f z := by
      simp only [Geometry.runExp, he, mul_sum, sum_mul, mul_assoc]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun t _ => ?_
      rw [sum_comm]
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun z _ => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (ball_hit_le hd hq r z) (hf z)

/-- The precise Appendix C.2 visited-spine claim. Its constant is twice
the unoriented dyadic score coefficient, using only G1's heat estimate. -/
theorem spineScoreClaim_of_heat (hd : 2 ≤ d) {H : ℝ} (hH : 0 ≤ H)
    (hheat : ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W)
        [DecidableRel G.Adj], (∀ v, G.degree v ≤ d+1) →
      ∀ k u v, greenJ G d k u v ≤ H / ((k:ℝ)+1)^2) :
    Geometry.SpineScoreClaim d := by
  refine ⟨2 * cycleCoef d H, ?_⟩
  intro W _ _ G _ hdeg q hq r
  obtain ⟨x,p,rfl⟩ := List.exists_cons_of_ne_nil (Geometry.mem_SP.1 hq).1
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) < d := by linarith
  have hden : 0 < (d:ℝ)-1 := by linarith
  have hC : 0 ≤ cycleCoef d H := by unfold cycleCoef; positivity
  have hc := Geometry.green_cs_le hC
    (CycleCode.additiveScore_of_heat hd hdeg hH (hheat W G hdeg)) x
  refine (ball_score_le (by omega : 1 ≤ d) hq r (Geometry.cs G d)
    (fun y => Geometry.cs_nonneg y)).trans ?_
  exact (mul_le_mul_of_nonneg_left hc (show (0:ℝ) ≤ (d:ℝ)^r by positivity)).trans_eq
    (by ring)

end CriticalCounting.HardCore.Walk.SpineScore
